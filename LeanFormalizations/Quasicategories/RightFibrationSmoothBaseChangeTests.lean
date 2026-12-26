module

import LeanFormalizations.Quasicategories.RightFibrationSmoothBaseChange
import all LeanFormalizations.Quasicategories.RightFibrationProperBaseChangeTests
import all LeanFormalizations.Quasicategories.ProperRightReplacementTests
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open CategoryTheory Limits SSet

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory SimplicialComponents
noncomputable section

-- Use both directions of the same empty pullback. The initial and terminal
-- vertices are δ₁ and δ₀, respectively.
private theorem endpoint_directions :
    IsIso (derivedComponentBaseChange
      (IsPullback.of_hasPullback terminalPoint initialPoint).flip.w) ∧
    ¬ IsIso ((derivedComponentBaseChange
      (IsPullback.of_hasPullback terminalPoint initialPoint).w).app
        ((projection _).obj (identityFibration P))) := by
  refine ⟨isIso_derivedComponentBaseChange_flip
    (IsPullback.of_hasPullback terminalPoint initialPoint) smoothMaps_terminalPoint, ?_⟩
  rw [derivedComponentBaseChange_eq]
  exact (endpoint_not_iso
    ((pushforwardBaseChange (IsPullback.of_hasPullback terminalPoint initialPoint).w).app
      ((projection _).obj (identityFibration P)))).2

-- A cofinal vertex need not remain cofinal on restriction to the other endpoint.
private theorem endpoint_cofinality :
    IsRightCofinal terminalPoint ∧
      ¬ IsRightCofinal (pullback.snd terminalPoint initialPoint) ∧ ¬ smoothMaps initialPoint := by
  have hv : IsRightCofinal terminalPoint :=
    isRightCofinal_of_rightAnodyne rightAnodyneExtensions_terminalEndpoint
  let sq := (IsPullback.of_hasPullback terminalPoint initialPoint).flip
  refine ⟨hv, fun h ↦ endpoint_directions.2 ((isIso_baseChange_identity_iff sq hv).2 h), ?_⟩
  intro h
  have := isIso_derivedComponentBaseChange_flip sq h
  apply endpoint_directions.2
  change IsIso ((derivedComponentBaseChange sq.flip.w).app _)
  infer_instance

-- For the invertible orientation the top arrow is still not cofinal.
-- Thus the cofinality hypothesis on b in the identity test is essential.
private theorem cofinality_hypothesis_needed :
    IsIso ((derivedComponentBaseChange
      (IsPullback.of_hasPullback terminalPoint initialPoint).flip.w).app
        ((projection _).obj (identityFibration P))) ∧
      ¬ IsRightCofinal (pullback.fst terminalPoint initialPoint) ∧
      ¬ IsRightCofinal initialPoint := by
  have h : ¬ IsRightCofinal (pullback.fst terminalPoint initialPoint) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (pullback.fst terminalPoint initialPoint)
      (pullback.snd terminalPoint initialPoint)]
    exact endpoint_cofinality.2.1
  have := endpoint_directions.1
  refine ⟨by infer_instance, h, fun hv ↦ h ?_⟩
  exact (isIso_baseChange_identity_iff
    (IsPullback.of_hasPullback terminalPoint initialPoint) hv).1 (by infer_instance)

end
end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
