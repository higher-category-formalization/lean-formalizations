module

public import LeanFormalizations.Quasicategories.LeftFibrationSmooth
public import LeanFormalizations.Quasicategories.KanReplacement
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Over

/-!
# Ordinary anodyne base change along Kan fibrations

For an actual pullback in simplicial slices along a Kan fibration, every
ordinary anodyne map pulls back to another ordinary anodyne map. The two
one-sided comparisons cover all horn indices. Transpose the horn lifting
problems along the slice dependent product to extend this to arbitrary
anodyne maps.

This supplies the horn and anodyne tests of
[Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 4.6.2, p. 177](https://people.math.rochester.edu/faculty/doug/otherpapers/cisinski-HCHA.pdf#page=193)
for the Kan case. It does not identify geometric weak equivalences or
supply the full homotopy-Cartesian test there.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories
open SSet
open SSet.modelCategoryQuillen (J)

set_option backward.defeqAttrib.useBackward true in
private theorem kan_star_map {A B : SSet.{u}} (X : SSet.{u}) (q : A ⟶ B)
    (hq : J.rlp q) : J.rlp ((Over.star X).map q).left := by
  let e : Arrow.mk (prod.map (𝟙 X) q) ≅ Arrow.mk (prod.map q (𝟙 X)) :=
    Arrow.isoMk (prod.braiding X A) (prod.braiding X B) (braid_natural (𝟙 X) q).symm
  exact (J.rlp.arrow_mk_iso_iff e).2
    (J.rlp.of_isPullback (IsPullback.of_prod_fst_with_id q X) hq)

/-- Pullback along a Kan fibration takes every actual horn in the slice
to an ordinary anodyne map, including both extreme horn indices. -/
theorem anodyneExtensions_horn_slicePullback_of_kanFibration {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p] (n : ℕ) (k : Fin (n + 2))
    (b : (Δ[n + 1] : SSet.{u}) ⟶ Y) :
    anodyneExtensions ((Over.pullback p).map
      (Over.homMk (SSet.horn (n + 1) k).ι :
        Over.mk ((SSet.horn (n + 1) k).ι ≫ b) ⟶ Over.mk b)).left := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 (inferInstance : Fibration p)
  rw [kanFibrations_eq_left_inf_right] at hp
  let j : Over.mk ((SSet.horn (n + 1) k).ι ≫ b) ⟶ Over.mk b := Over.homMk _
  by_cases hk : k < Fin.last (n + 1)
  · have hj : leftAnodyneExtensions j.left :=
      fun _ _ q hq ↦ hq _ (leftHornInclusions.intro k hk)
    exact leftAnodyneExtensions_le_anodyneExtensions _
      (leftAnodyne_pullback_of_rightFibrations hp.2 j hj)
  · have hk' : 0 < k := by
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_last] at hk ⊢
      omega
    have hj : rightAnodyneExtensions j.left :=
      fun _ _ q hq ↦ hq _ (rightHornInclusions.intro k hk')
    exact rightAnodyneExtensions_le_anodyneExtensions _
      (smoothMaps_of_leftFibrations hp.1 j hj)

/-- Pullback along a Kan fibration preserves ordinary anodyne maps in the slice. -/
theorem anodyneExtensions_slicePullback_of_kanFibration {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p] {A B : Over Y} (i : A ⟶ B)
    (hi : anodyneExtensions i.left) :
    anodyneExtensions ((Over.pullback p).map i).left := by
  let Q := Over.pullback p
  let : Q.IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  let R := Q.rightAdjoint
  let adj : Q ⊣ R := Adjunction.ofIsLeftAdjoint Q
  have dependentKanFibration {C D : Over X} (r : C ⟶ D) (hr : J.rlp r.left) :
      J.rlp (R.map r).left := by
    intro _ _ _ hj
    simp only [J, iSup_iff] at hj
    obtain ⟨n, ⟨k⟩⟩ := hj
    let j := (SSet.horn (n + 1) k).ι
    refine ⟨fun {f g} sq ↦ ?_⟩
    let b := g ≫ (R.obj D).hom
    let jOver : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
    let fOver : Over.mk (j ≫ b) ⟶ R.obj C := Over.homMk f (by
      change f ≫ (R.obj C).hom = j ≫ (g ≫ (R.obj D).hom)
      rw [← Over.w (R.map r), ← Category.assoc, sq.w, Category.assoc])
    let gOver : Over.mk b ⟶ R.obj D := Over.homMk g rfl
    let sqOver : CommSq fOver jOver (R.map r) gOver := ⟨Over.OverMorphism.ext sq.w⟩
    have h : anodyneExtensions (Q.map jOver).left :=
      anodyneExtensions_horn_slicePullback_of_kanFibration p n k b
    rw [anodyneExtensions_eq_llp_rlp] at h
    let : HasLiftingProperty (Q.map jOver).left r.left := h _ hr
    have lifts := (adj.hasLiftingProperty_iff jOver r).1 (HasLiftingProperty.over _ _)
    obtain ⟨l⟩ := (lifts.sq_hasLift sqOver).exists_lift
    exact CommSq.HasLift.mk' ⟨l.l.left, congrArg Over.Hom.left l.fac_left,
      congrArg Over.Hom.left l.fac_right⟩
  rw [anodyneExtensions_eq_llp_rlp] at hi ⊢
  intro C D q hq
  let r := (Over.star X).map q
  let : HasLiftingProperty i.left (R.map r).left :=
    hi _ (dependentKanFibration r (kan_star_map X q hq))
  have lifts := (adj.hasLiftingProperty_iff i r).2 (HasLiftingProperty.over _ _)
  exact ((Over.forgetAdjStar X).hasLiftingProperty_iff (Q.map i) q).2 lifts

/-- The actual pullback of an anodyne map is inverted by Kan replacement. -/
theorem isIso_toKanHomotopyCategory_map_slicePullback_of_anodyne_of_kanFibration
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] {A B : Over Y} (i : A ⟶ B)
    (hi : anodyneExtensions i.left) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback p).map i).left) :=
  isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (anodyneExtensions_slicePullback_of_kanFibration p i hi)

end LeanFormalizations.Quasicategories
