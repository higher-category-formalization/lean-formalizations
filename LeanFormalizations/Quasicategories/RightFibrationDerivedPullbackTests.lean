module

import LeanFormalizations.Quasicategories.RightFibrationDerivedPullback
import LeanFormalizations.Quasicategories.SmoothProductProjections
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import all LeanFormalizations.Quasicategories.ProperRightReplacementTests

open CategoryTheory Limits SSet

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory SimplicialComponents

noncomputable section

-- Product projection with the walking edge as fiber, restricted at the initial point.
private theorem square_derived_invertible :
    IsIso ((pullbackComparison initialPoint).app (Over.mk squareMap)) := by
  apply isIso_pullbackComparison_app_of_proper
  change smoothMaps (opFunctor.map squareMap)
  rw [show opFunctor.map squareMap = _ from (prodComparison_snd opEquivalence.functor B B).symm]
  exact smoothMaps_comp _ _ (smoothMaps_of_isIso (prodComparison opEquivalence.functor B B))
    (smoothMaps_prod_snd _ _)

-- The right-anodyne terminal vertex has an empty pullback over the initial vertex.
-- If the actual derived comparison were invertible there, naturality would
-- invert the map from this empty fiber to the fiber of the identity.
private theorem terminal_derived_not_invertible :
    smoothMaps terminalPoint ∧
      ¬ IsIso ((pullbackComparison initialPoint).app (Over.mk terminalPoint)) := by
  obtain ⟨hs, hi, _, _, _, _, hn⟩ := smooth_endpoint_comparison_not_inverted
  refine ⟨hs, ?_⟩
  intro h
  let α := pullbackComparison initialPoint
  let F := Over.pullback initialPoint ⋙ sliceComponents P
  let G := sliceComponents B ⋙ componentFunctor (pullbackFunctor initialPoint)
  have : IsIso (G.map endpointReplacement) :=
    let := isIso_sliceComponents_map_of_rightAnodyne endpointReplacement hi
    (componentFunctor (pullbackFunctor initialPoint)).map_isIso _
  have : IsIso (α.app (Over.mk (𝟙 B))) :=
    isIso_pullbackComparison_app_of_rightFibration initialPoint targetRF
  have : IsIso (α.app (Over.mk terminalPoint)) := h
  have : IsIso (F.map endpointReplacement ≫ α.app (Over.mk (𝟙 B))) := by
    rw [show F.map endpointReplacement ≫ α.app (Over.mk (𝟙 B)) =
      α.app (Over.mk terminalPoint) ≫ G.map endpointReplacement from
        α.naturality endpointReplacement]
    infer_instance
  have hu : IsIso (F.map endpointReplacement) := IsIso.of_isIso_comp_right _ (α.app _)
  exact hn ((NatIso.isIso_map_iff (projectionIsoSliceComponents P) comparison).2 hu)

end

end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
