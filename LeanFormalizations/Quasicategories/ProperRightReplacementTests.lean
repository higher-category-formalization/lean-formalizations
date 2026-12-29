module

import LeanFormalizations.Quasicategories.ProperRightReplacement
import LeanFormalizations.Quasicategories.SmoothProductProjections
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.SmoothVertexCriterion
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open SSet
noncomputable section

private abbrev terminalPoint : P ⟶ B := stdSimplex.δ (0 : Fin 2)
private abbrev endpointReplacement : Over.mk terminalPoint ⟶ Over.mk (𝟙 B) :=
  Over.homMk terminalPoint (Category.comp_id _)

private theorem smoothMaps_terminalPoint : smoothMaps terminalPoint := by
  apply smoothMaps_of_leftFibrations
  apply (leftFibrations_iff_op_rightFibrations _).2
  have e : Arrow.mk initialPoint ≅ Arrow.mk (SSet.opFunctor.map terminalPoint) :=
    Arrow.isoMk (stdSimplex.opIso ⦋0⦌).symm (stdSimplex.opIso ⦋1⦌).symm (by
      have h := stdSimplex_opIso_inv_naturality.{0} (SimplexCategory.δ (1 : Fin 2))
      rw [SimplexCategory.rev_map_δ] at h
      change stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map terminalPoint at h
      change (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map terminalPoint =
        initialPoint ≫ (stdSimplex.opIso ⦋1⦌).inv
      rw [stdSimplex.δ_one_eq_const] at h
      exact h.symm)
  exact (rightFibrations.arrow_mk_iso_iff e).1 rightFibrations_initialPoint

private theorem noPointInEndpointPullback (x : P ⟶ pullback terminalPoint initialPoint) : False := by
  apply noPointAtTerminal
  simpa only [Category.comp_id] using x ≫ (pullbackSymmetry terminalPoint initialPoint).hom

private abbrev source : RightFibrationCategory P :=
  ⟨(Over.pullback initialPoint).obj (Over.mk terminalPoint), by
    rintro _ _ _ @⟨n, i, hi⟩
    constructor
    intro a _ _
    exact (noPointInEndpointPullback (SSet.const (rightHornLastVertex n i hi) ≫ a)).elim⟩

private abbrev sourceReplacement : source.obj ⟶ source.obj := 𝟙 _
private abbrev target : RightFibrationCategory P := targetRF.baseChange initialPoint
private abbrev comparison : source ⟶ target := ⟨(Over.pullback initialPoint).map endpointReplacement⟩

-- Identity gives the right-fibrant replacement over the initial point. The strict
-- comparison is the map from the empty pullback to the pullback of the identity.
private theorem smooth_endpoint_comparison_not_inverted :
    smoothMaps terminalPoint ∧ rightAnodyneExtensions endpointReplacement.left ∧
      rightAnodyneExtensions sourceReplacement.left ∧
      sourceReplacement ≫ comparison.hom = (Over.pullback initialPoint).map endpointReplacement ∧
      Nonempty (Limits.IsInitial source.obj.left) ∧ IsIso target.obj.hom ∧
      ¬ IsIso ((SimplicialComponents.projection _).map comparison) := by
  refine ⟨smoothMaps_terminalPoint, rightAnodyneExtensions_terminalEndpoint,
    rightFibrations.llp.id_mem _, Category.id_comp _, ?_, ?_, ?_⟩
  · refine ⟨SSet.isInitialOfNotNonempty ?_⟩
    rintro ⟨v⟩
    exact noPointInEndpointPullback (yonedaEquiv.symm v)
  · exact (IsPullback.of_hasPullback (𝟙 B) initialPoint).isIso_snd_of_isIso
  · intro h
    obtain ⟨r, _, _⟩ := (RightFibrationCategory.isIso_projection_map_iff comparison).1 h
    let x : P ⟶ pullback (𝟙 B) initialPoint := pullback.lift initialPoint (𝟙 P) (by simp)
    exact noPointInEndpointPullback (x ≫ r.hom.left)

open RightFibrationCategory SimplicialComponents

-- Project a square onto the walking edge and restrict at its initial vertex.
-- The interval factor need not be Kan.
private abbrev squareMap : B ⨯ B ⟶ B := prod.snd

private theorem squareComparison (F : RightFibrationCategory (B ⨯ B)) :
    let D := (Over.map squareMap).obj F.obj
    ∃ (Y : RightFibrationCategory B) (Z : RightFibrationCategory P)
      (a : D ⟶ Y.obj) (b : (Over.pullback initialPoint).obj D ⟶ Z.obj)
      (c : Z ⟶ (pullbackOrdinary initialPoint).obj Y),
      rightAnodyneExtensions a.left ∧ rightAnodyneExtensions b.left ∧
      b ≫ c.hom = (Over.pullback initialPoint).map a ∧ pointwiseEquivalences P c ∧
      IsIso ((projection _).map c) := by
  apply exists_properPostcompositionComparison initialPoint squareMap _ F
  rw [show opFunctor.map squareMap = _ from (prodComparison_snd opEquivalence.functor B B).symm]
  exact smoothMaps_comp _ _ (smoothMaps_of_isIso (prodComparison opEquivalence.functor B B))
    (smoothMaps_prod_snd _ _)

end
end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
