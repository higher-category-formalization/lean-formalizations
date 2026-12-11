module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexGluing
public import LeanFormalizations.Quasicategories.SmoothMapsRightHornCriterion

import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Smoothness of covariant mapping simplex projections

For a right horn, every simplex outside the horn starts at the initial
vertex. This identifies its complement in the mapping simplex with the
corresponding complement in the product with the initial fiber. The
resulting pushout proves the right-horn tests for smoothness, as used in
[HTT §4.1.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L478-L493).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a right horn into the standard base of a covariant mapping
simplex is right anodyne. -/
theorem rightAnodyneExtensions_covariantMappingSimplex_horn {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u})
    (i : Fin (n + 2)) (hi : 0 < i) :
    rightAnodyneExtensions (pullback.fst (covariantMappingSimplexProjection A)
      (horn (n + 1) i).ι) := by
  let K := (Λ[n + 1, i] : SSet.{u})
  let j : K ⟶ Δ[n + 1] := (horn (n + 1) i).ι
  have hface : stdSimplex.face {0}ᶜ ≤ Subcomplex.range j := by
    intro d z hz
    exact ⟨⟨z, face_le_horn 0 i hi.ne d hz⟩, rfl⟩
  have pushout := isPushout_covariantMappingSimplex_of_face_zero_le_range A j hface
  let l := A.obj 0 ◁ j
  have hj : rightAnodyneExtensions j := fun _ _ q hq ↦ hq _ (rightHornInclusions.intro i hi)
  have hl : rightAnodyneExtensions l :=
    rightAnodyneExtensions_cartesianPushoutProduct hj
      (.ofIsInitialLeft (curriedTensor _) (initial.to (A.obj 0)) j initialIsInitial)
  exact rightFibrations.llp.of_isPushout pushout hl

set_option backward.isDefEq.respectTransparency false in
/-- The projection from a covariant mapping simplex to the standard simplex is smooth. -/
theorem smoothMaps_covariantMappingSimplexProjection {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    smoothMaps (covariantMappingSimplexProjection A) := by
  apply (smoothMaps_iff_rightHornPullbacks _).2
  intro m i hi b
  obtain ⟨g, rfl⟩ := stdSimplex.map_surjective b
  let restricted := g.toOrderHom.toFunctor ⋙ A
  let q := covariantMappingSimplexProjection restricted
  let p := covariantMappingSimplexProjection A
  let j := (horn (m + 1) i).ι
  let sq := isPullback_covariantMappingSimplexMap A g
  let hornSquare := (IsPullback.of_hasPullback q j).paste_horiz sq
  let sourceSquare : IsPullback (pullback.snd q j) (pullback.fst q j ≫ covariantMappingSimplexMap A g)
      (j ≫ stdSimplex.map g) p := hornSquare.flip
  let targetSquare : IsPullback q (covariantMappingSimplexMap A g) (stdSimplex.map g) p := sq.flip
  let jOver : Over.mk (j ≫ stdSimplex.map g) ⟶ Over.mk (stdSimplex.map g) := Over.homMk j rfl
  let comparison : Arrow.mk (pullback.fst q j) ≅ Arrow.mk ((Over.pullback p).map jOver).left :=
    Arrow.isoMk sourceSquare.isoPullback targetSquare.isoPullback (by
      change sourceSquare.isoPullback.hom ≫ ((Over.pullback p).map jOver).left =
        pullback.fst q j ≫ targetSquare.isoPullback.hom
      apply pullback.hom_ext
      · simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, jOver, Over.homMk_left,
          pullback.lift_fst, sourceSquare.isoPullback_hom_fst_assoc, targetSquare.isoPullback_hom_fst]
        exact (pullback.condition (f := q) (g := j)).symm
      · simp only [Category.assoc, Over.pullback_map_left, Over.mk_hom, pullback.lift_snd,
          sourceSquare.isoPullback_hom_snd, targetSquare.isoPullback_hom_snd])
  exact (rightFibrations.llp.arrow_mk_iso_iff comparison).1
    (rightAnodyneExtensions_covariantMappingSimplex_horn restricted i hi)

end LeanFormalizations.Quasicategories
