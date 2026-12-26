module

import LeanFormalizations.Quasicategories.RightFibrationProperBaseChange
import LeanFormalizations.Quasicategories.SmoothProductProjections
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import all LeanFormalizations.Quasicategories.ProperRightReplacementTests
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open SSet RightFibrationCategory SimplicialComponents
noncomputable section

private abbrev endpointTop : pullback terminalPoint initialPoint ⟶ P := pullback.fst _ _
private abbrev endpointLeft : pullback terminalPoint initialPoint ⟶ P := pullback.snd _ _
private abbrev endpointIdentity : RightFibrationCategory P :=
  ⟨Over.mk (𝟙 P), rightFibrations.id_mem _⟩

private abbrev endpointSource : RightFibrationCategory P :=
  pushforwardObject endpointLeft ((pullbackOrdinary endpointTop).obj endpointIdentity)
private abbrev endpointTarget : RightFibrationCategory P :=
  (pullbackOrdinary initialPoint).obj (pushforwardObject terminalPoint endpointIdentity)

private def endpointSourceToEmpty : endpointSource ⟶ source := by
  let D := (pullbackOrdinary endpointTop).obj endpointIdentity
  let i := pushforwardUnit endpointLeft D
  let a : (Over.map endpointLeft).obj D.obj ⟶ source.obj :=
    Over.homMk (pullback.snd (𝟙 P) endpointTop) rfl
  let sq : CommSq a.left i.left source.obj.hom endpointSource.obj.hom :=
    ⟨a.w.trans i.w.symm⟩
  have : sq.HasLift :=
    ((rightAnodyne_pushforwardUnit endpointLeft D) _ source.property).sq_hasLift sq
  exact ⟨Over.homMk sq.lift sq.fac_right⟩

private def endpointTargetPoint : P ⟶ endpointTarget.obj.left := by
  let Y := pushforwardObject terminalPoint endpointIdentity
  let i := pushforwardUnit terminalPoint endpointIdentity
  let sq : CommSq i.left terminalPoint Y.obj.hom (𝟙 B) :=
    ⟨by
      have h := i.w
      change i.left ≫ Y.obj.hom = 𝟙 P ≫ terminalPoint at h
      simpa only [Category.id_comp, Category.comp_id] using h⟩
  have : sq.HasLift := (rightAnodyneExtensions_terminalEndpoint _ Y.property).sq_hasLift sq
  exact pullback.lift (initialPoint ≫ sq.lift) (𝟙 P) (by
    rw [Category.assoc, sq.fac_right, Category.comp_id, Category.id_comp])

-- The source replacement maps over the point into the empty endpoint pullback.
-- The target has a vertex over the initial endpoint by lifting along the terminal endpoint.
private theorem endpoint_not_iso
    (f : (projection _).obj endpointSource ⟶ (projection _).obj endpointTarget) :
    smoothMaps terminalPoint ∧ ¬ IsIso f := by
  refine ⟨smoothMaps_terminalPoint, ?_⟩
  intro hf
  let := hf
  let r : endpointTarget ⟶ endpointSource := (projection _).preimage (inv f)
  exact noPointInEndpointPullback
    (endpointTargetPoint ≫ r.hom.left ≫ endpointSourceToEmpty.hom.left)

-- In particular the mate itself fails, even for the chosen factorizations.
private theorem endpoint_mate_not_invertible :
    smoothMaps terminalPoint ∧
      ¬ IsIso (pushforwardBaseChange (IsPullback.of_hasPullback terminalPoint initialPoint).w) := by
  refine ⟨smoothMaps_terminalPoint, ?_⟩
  intro h
  let m := pushforwardBaseChange (IsPullback.of_hasPullback terminalPoint initialPoint).w
  exact (endpoint_not_iso (m.app ((projection _).obj endpointIdentity))).2
    (by change IsIso (m.app _); infer_instance)

-- Projection of a square is proper. Use the same initial endpoint to restrict.
private theorem square_mate_invertible :
    IsIso (pushforwardBaseChange (IsPullback.of_hasPullback squareMap initialPoint).w) := by
  apply isIso_pushforwardBaseChange (IsPullback.of_hasPullback squareMap initialPoint)
  rw [show opFunctor.map squareMap = _ from (prodComparison_snd opEquivalence.functor B B).symm]
  exact smoothMaps_comp _ _ (smoothMaps_of_isIso (prodComparison opEquivalence.functor B B))
    (smoothMaps_prod_snd _ _)

end
end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
