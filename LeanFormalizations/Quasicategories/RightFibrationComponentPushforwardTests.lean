module

import LeanFormalizations.Quasicategories.RightFibrationComponentPushforward
import all LeanFormalizations.Quasicategories.ProperRightReplacementTests
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory SimplicialComponents

noncomputable section

private abbrev pointRF : RightFibrationCategory P :=
  ⟨Over.mk (𝟙 P), rightFibrations.id_mem _⟩

-- The terminal endpoint is right anodyne. If it were a right fibration, its
-- self-lift would give a point in the empty pullback over the other endpoint.
private theorem postcomposition_not_right :
    ¬ rightFibrations ((Over.map terminalPoint).obj pointRF.obj).hom := by
  change ¬ rightFibrations (𝟙 P ≫ terminalPoint)
  rw [Category.id_comp]
  intro hp
  have sq : CommSq (𝟙 P) terminalPoint terminalPoint (𝟙 B) := ⟨by simp⟩
  have : sq.HasLift := (rightAnodyneExtensions_terminalEndpoint _ hp).sq_hasLift sq
  exact noPointInEndpointPullback
    (pullback.lift (initialPoint ≫ sq.lift) (𝟙 P) (by rw [Category.assoc, sq.fac_right]; simp))

private abbrev face : (Over.map terminalPoint).obj pointRF.obj ⟶ targetRF.obj :=
  Over.homMk terminalPoint (by simp [pointRF, targetRF])

private abbrev intoIdentity : pushforwardObject terminalPoint pointRF ⟶ targetRF :=
  ⟨Over.homMk (pushforwardObject terminalPoint pointRF).obj.hom (Category.comp_id _)⟩

private abbrev overPoint : pointRF ⟶ (pullbackOrdinary terminalPoint).obj targetRF :=
  ⟨(Over.mapPullbackAdj terminalPoint).homEquiv pointRF.obj targetRF.obj face⟩

-- Compare both directions at the actual triangle, including the replacement unit.
private theorem endpoint_roundtrip :
    let e := (pushforwardComponentsAdjunction terminalPoint).homEquiv
      ((projection _).obj pointRF) ((projection _).obj targetRF)
    rightAnodyneExtensions (pushforwardUnit terminalPoint pointRF).left ∧
      e ((projection (RightFibrationCategory B)).map intoIdentity) = (projection (RightFibrationCategory P)).map overPoint ∧
      e.symm ((projection (RightFibrationCategory P)).map overPoint) = (projection (RightFibrationCategory B)).map intoIdentity := by
  have h : pushforwardUnit terminalPoint pointRF ≫ intoIdentity.hom = face := by
    apply Over.OverMorphism.ext
    exact (Over.w (pushforwardUnit terminalPoint pointRF)).trans (Category.id_comp _)
  refine ⟨rightAnodyne_pushforwardUnit _ _, ?_, ?_⟩
  · refine (pushforwardComponentsAdjunction_homEquiv _ _ _ intoIdentity).trans ?_
    rw [h]
    rfl
  · apply pushforwardComponentsAdjunction_homEquiv_symm
    exact h.trans (((Over.mapPullbackAdj terminalPoint).homEquiv
      pointRF.obj targetRF.obj).symm_apply_apply face).symm

end

end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
