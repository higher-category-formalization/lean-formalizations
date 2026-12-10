module

public import LeanFormalizations.CompleteSegalSpaces.Reedy
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Vertical discreteness and the zero row

Making each horizontal level vertically constant is left adjoint to taking
its vertical vertices. This is the ambient adjunction in Riehl–Verity,
*Elements of ∞-Category Theory*, (E.2.3), used in the Joyal–Tierney comparison.
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Regard a simplicial set as a simplicial space with constant vertical levels. -/
abbrev verticallyDiscrete : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  (whiskeringRight SimplexCategoryᵒᵖ (Type u) SSet.{u}).obj (Functor.const _)

/-- The limit of vertically constant diagrams is vertically constant, level by
level. This supplies finite-product preservation for Riehl–Verity E.2.2. -/
instance verticallyDiscrete_preservesLimits : PreservesLimits verticallyDiscrete.{u} :=
  inferInstanceAs (PreservesLimits
    ((whiskeringRight SimplexCategoryᵒᵖ (Type u) SSet.{u}).obj (Functor.const _)))

noncomputable example : IsTerminal (verticallyDiscrete.obj (⊤_ SSet.{u})) :=
  IsTerminal.isTerminalObj _ _ terminalIsTerminal

example : IsIso (prodComparison verticallyDiscrete (Δ[1] : SSet.{u}) Δ[1]) :=
  inferInstance

/-- Take the vertical vertices in each horizontal level. -/
abbrev rowZero : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  (whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))

set_option backward.defeqAttrib.useBackward true in
private def verticalConstAdj :
    (Functor.const SimplexCategoryᵒᵖ : Type u ⥤ SSet.{u}) ⊣
      (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌) where
  unit := (Functor.constCompEvaluationObj (Type u) (op ⦋0⦌)).hom
  counit :=
    { app X := (coneOfDiagramInitial (initialOpOfTerminal SimplexCategory.isTerminalZero) X).π
      naturality := by
        intro X Y f
        ext d x
        exact ConcreteCategory.congr_hom
          (f.naturality (SimplexCategory.isTerminalZero.from d.unop).op).symm x }

/-- Because the zero simplex is terminal in the simplex category, the
constant-presheaf adjunction applies in each horizontal level. -/
@[no_expose] def verticallyDiscreteAdjRowZero :
    verticallyDiscrete.{u} ⊣ rowZero.{u} :=
  verticalConstAdj.whiskerRight SimplexCategoryᵒᵖ

/-- The counit extends vertical vertices to constant simplices in each degree. -/
theorem verticallyDiscreteAdjRowZero_counit_app
    (X : SimplicialObject SSet.{u}) (n d : SimplexCategoryᵒᵖ) :
    ((verticallyDiscreteAdjRowZero.counit.app X).app n).app d =
      (X.obj n).map (SimplexCategory.isTerminalZero.from d.unop).op := by
  simp [verticallyDiscreteAdjRowZero, verticalConstAdj, coneOfDiagramInitial]
  rfl

/-- The zero row of a vertically discrete simplicial space recovers the input
simplicial set via the adjunction unit. -/
theorem verticallyDiscreteAdjRowZero_unit_isIso :
    IsIso (verticallyDiscreteAdjRowZero.{u}).unit := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro X
  change IsIso (𝟙 X)
  infer_instance

example (X : SimplicialObject SSet.{u}) :
    rowZero.obj X = horizontalColumn X (op ⦋0⦌) := rfl

-- The walking arrow returns to the same simplicial set along the unit.
example : IsIso (verticallyDiscreteAdjRowZero.{u}.unit.app (Δ[1] : SSet.{u})) := by
  let : IsIso (verticallyDiscreteAdjRowZero.{u}).unit := verticallyDiscreteAdjRowZero_unit_isIso
  infer_instance

end LeanFormalizations.CompleteSegalSpaces
