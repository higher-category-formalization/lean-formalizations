module

import LeanFormalizations.Quasicategories.MappingSimplexFinalEdgeApproximation

open CategoryTheory Limits MonoidalCategory SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

example :
    stdSimplex.δ (1 : Fin 2) ≫ terminalSimplexEdge.{1} 2 =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ (2 : Fin 4)) := by
  simp only [CosimplicialObject.δ, terminalSimplexEdge, ← Functor.map_comp]
  exact congrArg stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)

example :
    stdSimplex.δ (0 : Fin 2) ≫ terminalSimplexEdge.{1} 2 =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ (3 : Fin 4)) := by
  simp only [CosimplicialObject.δ, terminalSimplexEdge, ← Functor.map_comp]
  exact congrArg stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)

private noncomputable abbrev attachingMap :
    (Δ[1] : SSet.{1}) ⊗ Δ[2] ⟶ (Δ[1] : SSet.{1}) ⊗ Δ[3] :=
  (Δ[1] : SSet.{1}) ◁ stdSimplex.δ (0 : Fin 4)

example : SSet.innerAnodyneExtensions (finalEdgeApproximationComparison attachingMap) :=
  innerAnodyneExtensions_finalEdgeApproximationComparison attachingMap

example :
    finalEdgeCylinderMap attachingMap ≫ finalEdgeApproximationComparison attachingMap =
      ((Δ[1] : SSet.{1}) ◁ terminalSimplexEdge 2) ≫ pushout.inl _ _ :=
  finalEdgeCylinderMap_comparison attachingMap

example : Mono (finalEdgeCylinderMap attachingMap) := by
  apply mono_finalEdgeCylinderMap
  let : Mono (finalEdgeAttachingVertex.{1} 2) :=
    stdSimplex.isTerminalObj₀.mono_from _
  let : Mono ((Δ[1] : SSet.{1}) ◁ finalEdgeAttachingVertex 2) :=
    (tensorLeft (Δ[1] : SSet.{1})).map_mono _
  let : Mono attachingMap := (tensorLeft (Δ[1] : SSet.{1})).map_mono _
  infer_instance

end LeanFormalizations.Quasicategories
