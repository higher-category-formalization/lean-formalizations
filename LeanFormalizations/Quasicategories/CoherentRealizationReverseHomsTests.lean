module

import LeanFormalizations.Quasicategories.CoherentRealizationReverseHoms
import LeanFormalizations.Quasicategories.CovariantMappingSimplexFibers
import Mathlib.CategoryTheory.ComposableArrows.Basic

open CategoryTheory EnrichedCategory Limits Opposite
open scoped Simplicial MonoidalCategory

namespace LeanFormalizations.Quasicategories.CoherentRealizationReverseHomsTests

open CoherentWeight RightMappingComparison SSet

attribute [local instance] enrichedFunctorCategory

noncomputable section

private abbrev chart : Fin 4 ⥤ SSet.{0} :=
  ComposableArrows.mk₃ (𝟙 (Δ[0] : SSet.{0})) (𝟙 _) (stdSimplex.δ (1 : Fin 2))

private abbrev projection := covariantMappingSimplexProjection chart

private def lastVertex : (covariantMappingSimplex chart) _⦋0⦌ :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋3⦌ 3, stdSimplex.obj₀Equiv.symm 1⟩

private def firstVertex : (covariantMappingSimplex chart) _⦋0⦌ :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋3⦌ 0, stdSimplex.obj₀Equiv.symm 0⟩

example : pullback projection (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)) ≅
    (Δ[0] : SSet.{0}) :=
  covariantMappingSimplexVertexFiberIso chart 0

example : pullback projection (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3)) ≅
    (Δ[1] : SSet.{0}) :=
  covariantMappingSimplexVertexFiberIso chart 3

private theorem firstLabel : stdSimplex.obj₀Equiv (projection.app (op ⦋0⦌) firstVertex) = 0 := rfl
private theorem lastLabel : stdSimplex.obj₀Equiv (projection.app (op ⦋0⦌) lastVertex) = 3 := rfl

private theorem reverse_order :
    stdSimplex.obj₀Equiv (projection.app (op ⦋0⦌) firstVertex) <
      stdSimplex.obj₀Equiv (projection.app (op ⦋0⦌) lastVertex) := by
  rw [firstLabel, lastLabel]
  decide

variable {R : SSet.{0} ⥤ SCat.{0}} (e : stdSimplex ⋙ R ≅ ordinals.{0})
  (v : R ⋙ objects ≅ vertices)

include e in
example : ((e.hom.app ⦋3⦌).obj ((R.map projection).obj (vertex R v lastVertex))).as.down = 3 :=
  (ordinalLabel_realizedVertex_map e v projection lastVertex).trans lastLabel

include e in
example : Limits.IsInitial (realizedHom R v lastVertex firstVertex) :=
  isInitial_realizedHom_of_projectedVertex_lt e v projection reverse_order

include e in
private theorem actual_reverse_map_isIso :
    IsIso ((R.map projection).map (vertex R v lastVertex) (vertex R v firstVertex)) :=
  isIso_realizedHom_map_of_projectedVertex_lt e v (q := 𝟙 _) projection
    (Category.comp_id _) reverse_order

end
end LeanFormalizations.Quasicategories.CoherentRealizationReverseHomsTests
