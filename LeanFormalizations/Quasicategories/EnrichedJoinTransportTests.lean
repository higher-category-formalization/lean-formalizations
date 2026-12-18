module

import LeanFormalizations.Quasicategories.EnrichedJoinTransport
import LeanFormalizations.Quasicategories.FilteredUniverse

/-! Lift the enrichment of the intermediate face of the standard triangle.
The inverse transport recovers the path across the two endpoints, including
the omission of the middle vertex. -/

open CategoryTheory EnrichedCategory MonoidalCategory Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev EdgeThickening := SimplicialThickening (ULift.{0} (Fin 2))
private abbrev TriangleThickening := SimplicialThickening (ULift.{0} (Fin 3))
private abbrev left : EdgeThickening := ⟨⟨0⟩⟩
private abbrev right : EdgeThickening := ⟨⟨1⟩⟩

private def skipMiddle : EnrichedFunctor SSet.{0} EdgeThickening TriangleThickening :=
  SimplicialThickening.functor (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap

private noncomputable def transportEquiv :=
  enrichedFunctorTransportEquiv (C := EdgeThickening) (D := TriangleThickening)
    (SSet.uliftFunctor.{1, 0}) fullyFaithfulSSetULift

private noncomputable def recovered : EnrichedFunctor SSet.{0} EdgeThickening TriangleThickening :=
  transportEquiv.symm (enrichedFunctorTransport (SSet.uliftFunctor.{1, 0}) skipMiddle)

example : (recovered.obj left).as.down = 0 ∧ (recovered.obj right).as.down = 2 := by
  have h : recovered = skipMiddle := transportEquiv.symm_apply_apply skipMiddle
  rw [h]
  exact ⟨rfl, rfl⟩

private noncomputable def recoveredPath :=
  (recovered.map left right).app (op ⦋0⦌)
    ((SimplicialThickening.pathVertex (show left.as ≤ right.as by decide)).app (op ⦋0⦌) PUnit.unit)

example : (⟨1⟩ : ULift.{0} (Fin 3)) ∉ (recoveredPath.obj 0).I := by
  have h : recovered = skipMiddle := transportEquiv.symm_apply_apply skipMiddle
  unfold recoveredPath
  rw [h]
  change (⟨1⟩ : ULift.{0} (Fin 3)) ∉
    Set.image (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap _
  rintro ⟨⟨k⟩, _, hk⟩
  fin_cases k
  · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg ULift.down hk)
  · exact (by decide : (2 : Fin 3) ≠ 1) (congrArg ULift.down hk)

end LeanFormalizations.Quasicategories
