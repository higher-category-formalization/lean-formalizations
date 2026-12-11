module

public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import LeanFormalizations.Quasicategories.SmoothMaps

import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The right-horn criterion for smooth maps

Smoothness can be tested on right horns over the base. The dependent product
transfers the horn tests to the right lifting property in the slice. This is
the reduction used in
[HTT §4.1.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L478-L493).
-/

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

set_option backward.defeqAttrib.useBackward true in
private theorem rightFibrations_star_map {A B : SSet.{u}} (X : SSet.{u}) (q : A ⟶ B)
    (hq : rightFibrations q) : rightFibrations ((Over.star X).map q).left := by
  let e : Arrow.mk (prod.map (𝟙 X) q) ≅ Arrow.mk (prod.map q (𝟙 X)) :=
    Arrow.isoMk (prod.braiding X A) (prod.braiding X B) (braid_natural (𝟙 X) q).symm
  exact (rightFibrations.arrow_mk_iso_iff e).2
    (rightFibrations.of_isPullback (IsPullback.of_prod_fst_with_id q X) hq)

/-- A simplicial map is smooth exactly when every right horn over the base
pulls back to a right anodyne map. -/
theorem smoothMaps_iff_rightHornPullbacks {X Y : SSet.{u}} (p : X ⟶ Y) :
    smoothMaps p ↔ ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i →
      ∀ (b : (Δ[n + 1] : SSet.{u}) ⟶ Y),
        rightAnodyneExtensions ((Over.pullback p).map
          (Over.homMk (SSet.horn (n + 1) i).ι :
            Over.mk ((SSet.horn (n + 1) i).ι ≫ b) ⟶ Over.mk b)).left := by
  constructor
  · intro hp n i hi b
    exact hp _ (fun _ _ q hq ↦ hq _ (rightHornInclusions.intro i hi))
  · intro horns A B i hi
    let Q := Over.pullback p
    let : Q.IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
    let R := Q.rightAdjoint
    let adj : Q ⊣ R := Adjunction.ofIsLeftAdjoint Q
    have dependentRightFibration {C D : Over X} (r : C ⟶ D) (hr : rightFibrations r.left) :
        rightFibrations (R.map r).left := by
      rintro _ _ _ @⟨n, k, hk⟩
      let j := (SSet.horn (n + 1) k).ι
      refine ⟨fun {f g} sq ↦ ?_⟩
      let b := g ≫ (R.obj D).hom
      let jOver : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
      let fOver : Over.mk (j ≫ b) ⟶ R.obj C := Over.homMk f (by
        change f ≫ (R.obj C).hom = j ≫ (g ≫ (R.obj D).hom)
        rw [← Over.w (R.map r), ← Category.assoc, sq.w, Category.assoc])
      let gOver : Over.mk b ⟶ R.obj D := Over.homMk g rfl
      let sqOver : CommSq fOver jOver (R.map r) gOver := ⟨Over.OverMorphism.ext sq.w⟩
      let : HasLiftingProperty (Q.map jOver).left r.left := horns n k hk b _ hr
      have lifts := (adj.hasLiftingProperty_iff jOver r).1 (HasLiftingProperty.over _ _)
      obtain ⟨l⟩ := (lifts.sq_hasLift sqOver).exists_lift
      exact CommSq.HasLift.mk' ⟨l.l.left, congrArg Over.Hom.left l.fac_left,
        congrArg Over.Hom.left l.fac_right⟩
    intro C D q hq
    let r := (Over.star X).map q
    let : HasLiftingProperty i.left (R.map r).left :=
      hi _ (dependentRightFibration r (rightFibrations_star_map X q hq))
    have lifts := (adj.hasLiftingProperty_iff i r).2 (HasLiftingProperty.over _ _)
    exact ((Over.forgetAdjStar X).hasLiftingProperty_iff (Q.map i) q).2 lifts

end LeanFormalizations.Quasicategories
