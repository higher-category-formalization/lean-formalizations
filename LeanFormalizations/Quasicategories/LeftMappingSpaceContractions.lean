module

public import LeanFormalizations.Quasicategories.MappingSpaceDuality
public import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Left mapping simplicial sets at initial and final vertices

The actual left mapping simplicial sets out of an initial vertex or
into a final vertex lift against all monomorphisms over the terminal
object. The right mapping-space result transfers along the actual
opposite isomorphism. See HTT Proposition 1.2.12.4 and Remarks
1.2.2.5 and 1.2.12.6, and Cnossen, *Stable Homotopy Theory and Higher
Algebra*, Definition 4.1.1 and Lemma 4.1.7.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem rlp_terminal_leftMappingSpace_of_op {X : SSet.{u}} (x y : X _⦋0⦌)
    (h : (monomorphisms SSet.{u}).rlp (terminal.from
      (rightMappingSpace (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)))) :
    (monomorphisms SSet.{u}).rlp (terminal.from (leftMappingSpace x y)) := by
  let F := SSet.opEquivalence.{u}.functor
  let f := terminal.from (leftMappingSpace x y)
  let g := terminal.from (rightMappingSpace (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))
  let terminalIso := (terminalIsTerminal.isTerminalObj F).uniqueUpToIso terminalIsTerminal
  let e : Arrow.mk (F.map f) ≅ Arrow.mk g :=
    Arrow.isoMk (leftMappingSpaceOpIso x y) terminalIso (terminalIsTerminal.hom_ext _ _)
  intro A B i hi
  let : Mono i := hi
  have hm : Mono (F.map i) := inferInstance
  exact (F.hasLiftingProperty_iff_of_isEquivalence i f).1
    ((HasLiftingProperty.iff_of_arrow_iso_right (F.map i) e).2 (h _ hm))

/-- A final vertex becomes initial after taking the opposite. -/
theorem isInitial_op_of_isFinal {X : SSet.{u}} {y : X _⦋0⦌} (hy : IsFinal X y) :
    IsInitial X.op (SSet.opObjEquiv.symm y) := by
  let e : X ≅ X.op.op := (SSet.opFunctorCompOpFunctorIso.app X).symm
  exact IsFinal.map_iso hy e

/-- The left mapping simplicial set out of a specified initial vertex
lifts against all monomorphisms over the terminal object. -/
theorem leftMappingSpace_terminal_rlp_of_isInitial {X : SSet.{u}} (x y : X _⦋0⦌)
    (hx : IsInitial X x) :
    (monomorphisms SSet.{u}).rlp (terminal.from (leftMappingSpace x y)) :=
  rlp_terminal_leftMappingSpace_of_op x y (by
    rw [SSet.rlp_monomorphisms]
    exact rightMappingSpace_terminal_rlp_of_isFinal _ _ hx)

/-- The left mapping simplicial set into a specified final vertex
lifts against all monomorphisms over the terminal object. -/
theorem leftMappingSpace_terminal_rlp_of_isFinal {X : SSet.{u}} (x y : X _⦋0⦌)
    (hy : IsFinal X y) :
    (monomorphisms SSet.{u}).rlp (terminal.from (leftMappingSpace x y)) :=
  rlp_terminal_leftMappingSpace_of_op x y (by
    rw [SSet.rlp_monomorphisms]
    exact rightMappingSpace_terminal_rlp_of_isInitial _ _ (isInitial_op_of_isFinal hy))

end LeanFormalizations.Quasicategories
