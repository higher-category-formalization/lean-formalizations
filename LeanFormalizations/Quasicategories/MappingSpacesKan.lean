module

public import LeanFormalizations.Quasicategories.MappingSpaceDuality
public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpaceHorns

import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Mapping simplicial sets are Kan complexes

The right mapping simplicial set fills every positive-index horn, by
the actual right mapping space horn construction. The right horn
criterion then makes it Kan, and simplicial reversal gives the left
mapping simplicial set case. See HTT §1.2.2 and Proposition 1.2.5.1.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- The actual right mapping simplicial set of a quasicategory is Kan. -/
theorem rightMappingSpace_kanComplex {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    (rightMappingSpace x y).KanComplex := by
  apply (rightFibrations_terminal_iff_kanComplex _).1
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨h, hh⟩ := rightMappingSpace_rightHornFilling x y hi f
  exact ⟨⟨{ l := h, fac_left := hh, fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩

private theorem kanComplex_of_simplicialIso {U V : SSet.{u}} (i : U ≅ V) [V.KanComplex] :
    U.KanComplex := by
  have : Fibration i.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact isFibrant_of_fibration i.hom

/-- The actual left mapping simplicial set of a quasicategory is Kan. -/
theorem leftMappingSpace_kanComplex {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    (leftMappingSpace x y).KanComplex := by
  let : X.op.Quasicategory := quasicategory_op
  let : (rightMappingSpace (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (leftMappingSpace x y).op.KanComplex := kanComplex_of_simplicialIso (leftMappingSpaceOpIso x y)
  let : (leftMappingSpace x y).op.op.KanComplex := inferInstance
  let doubleOp : (leftMappingSpace x y).op.op ≅ leftMappingSpace x y :=
    SSet.opFunctorCompOpFunctorIso.app (leftMappingSpace x y)
  exact kanComplex_of_simplicialIso doubleOp.symm

end LeanFormalizations.Quasicategories
