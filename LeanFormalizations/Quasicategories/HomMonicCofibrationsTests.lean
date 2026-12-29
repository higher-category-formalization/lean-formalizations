module

import LeanFormalizations.Quasicategories.HomCofibrationObstruction
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

open CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (toUnit)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.HomMonicCofibrationsTests

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators HomMonicCofibrations
open HomCofibrationObstruction
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

-- This is a genuine mixed left map, with empty reverse Hom and unchanged labels.
-- The original forward map includes just the boundary of the triangle.
private abbrev cell := walkingSimplicialArrow.map (∂Δ[2].ι : _ ⟶ (Δ[2] : SSet.{0}))
example : Mono (cell.map .source .target) ∧ Mono (cell.map .target .source) := by
  have h := generatingCofibrations.le_llp_rlp cell (.boundary 2)
  exact ⟨mono_of_left cell h _ _, mono_of_left cell h _ _⟩

-- The probe retains the two *different restrictions* of the same original edge.
private abbrev I := asSCat (Δ[1] : SSet.{0})
private def chosenEdge : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
example : let e := ((embed I).map .source .target).app (op ⦋1⦌) chosenEdge
    e (op ⦋0⦌) (SimplexCategory.δ 0).op ≠ e (op ⦋0⦌) (SimplexCategory.δ 1).op := by
  intro e h
  have eq := Option.some.inj (show some ((Δ[1] : SSet.{0}).δ 0 chosenEdge) = some (Δ[1].δ 1 chosenEdge) from h)
  have bad : (1 : Fin 2) = 0 := congrArg (fun v : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ v 0) eq
  exact (by decide : (1 : Fin 2) ≠ 0) bad

private abbrev K := nerve FlagObj
private abbrev fold := walkingSimplicialArrow.map (toUnit K)
private def edge (b : Bool) : K _⦋1⦌ := ComposableArrows.mk₁ (show FlagObj.star ⟶ FlagObj.star from b)

-- All vertices agree in this forward Hom, but its two edges need not agree.
-- The original generator lifting condition rules out their identification.
example : Function.Injective ((fold.map .source .target).app (op ⦋0⦌)) ∧
    ¬ generatingCofibrations.rlp.llp fold := by
  constructor
  · intro a b _
    apply nerveEquiv.injective
    cases (nerveEquiv a); cases (nerveEquiv b); rfl
  · intro h
    have eq := injective_of_left fold h .source .target (op ⦋1⦌) (a₁ := edge false) (a₂ := edge true)
      (Subsingleton.elim (α := PUnit) _ _)
    have : false = true := congrArg (fun t : ComposableArrows FlagObj 1 ↦ (t.map' 0 1 : Bool)) eq
    cases this

-- In a reverse empty Hom the coefficient `none` is a genuine test value. It
-- makes the probe inhabited but is not the image of an old arrow.
private abbrev W := asSCat (𝟙_ SSet.{0})
example : ¬ Function.Surjective (((embed W).map .target .source).app (op ⦋0⦌)) := by
  intro h
  obtain ⟨a, _⟩ := h (fun _ _ ↦ none)
  exact a.property

end
end LeanFormalizations.Quasicategories.HomMonicCofibrationsTests
