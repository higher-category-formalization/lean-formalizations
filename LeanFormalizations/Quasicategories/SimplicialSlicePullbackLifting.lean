module

public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Lifting tests for simplicial slice pullback

The dependent product reduces lifting tests for pulled-back maps to those for
the generators over the base. For inner anodynes this gives the reduction
to horn inclusions in the proof of
[Hebestreit–Heuts–Ruit, Proposition 5.9](https://arxiv.org/pdf/2111.00069v2#page=28).
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

set_option backward.defeqAttrib.useBackward true in
private theorem property_star_map (P : MorphismProperty SSet.{u}) [P.IsStableUnderBaseChange]
    {U V : SSet.{u}} (X : SSet.{u}) (q : U ⟶ V) (hq : P q) :
    P ((Over.star X).map q).left := by
  let e : Arrow.mk (prod.map (𝟙 X) q) ≅ Arrow.mk (prod.map q (𝟙 X)) :=
    Arrow.isoMk (prod.braiding X U) (prod.braiding X V) (braid_natural (𝟙 X) q).symm
  exact (P.arrow_mk_iso_iff e).2
    (P.of_isPullback (IsPullback.of_prod_fst_with_id q X) hq)

/-- It suffices to test a simplicial slice pullback on the generators of the
source lifting class, with every possible structure map into the base. -/
theorem slicePullback_llp_iff_generators {X Y : SSet.{u}} (p : X ⟶ Y)
    (G P : MorphismProperty SSet.{u}) [P.IsStableUnderBaseChange] :
    (∀ ⦃A B : Over Y⦄ (i : A ⟶ B), G.rlp.llp i.left →
      P.llp ((Over.pullback p).map i).left) ↔
    (∀ ⦃U V : SSet.{u}⦄ (j : U ⟶ V), G j → ∀ (b : V ⟶ Y),
      P.llp ((Over.pullback p).map
        (Over.homMk j : Over.mk (j ≫ b) ⟶ Over.mk b)).left) := by
  constructor
  · intro h U V j hj b
    exact h _ (G.le_llp_rlp j hj)
  · intro generators A B i hi
    let Q := Over.pullback p
    let : Q.IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
    let R := Q.rightAdjoint
    let adj : Q ⊣ R := Adjunction.ofIsLeftAdjoint Q
    have dependentRlp {C D : Over X} (r : C ⟶ D) (hr : P r.left) :
        G.rlp (R.map r).left := by
      intro U V j hj
      refine ⟨fun {f g} sq ↦ ?_⟩
      let b := g ≫ (R.obj D).hom
      let jOver : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
      let fOver : Over.mk (j ≫ b) ⟶ R.obj C := Over.homMk f (by
        change f ≫ (R.obj C).hom = j ≫ (g ≫ (R.obj D).hom)
        rw [← Over.w (R.map r), ← Category.assoc, sq.w, Category.assoc])
      let gOver : Over.mk b ⟶ R.obj D := Over.homMk g rfl
      let sqOver : CommSq fOver jOver (R.map r) gOver := ⟨Over.OverMorphism.ext sq.w⟩
      let : HasLiftingProperty (Q.map jOver).left r.left := generators j hj b _ hr
      have lifts := (adj.hasLiftingProperty_iff jOver r).1 (HasLiftingProperty.over _ _)
      obtain ⟨l⟩ := (lifts.sq_hasLift sqOver).exists_lift
      exact CommSq.HasLift.mk' ⟨l.l.left, congrArg Over.Hom.left l.fac_left,
        congrArg Over.Hom.left l.fac_right⟩
    intro C D q hq
    let r := (Over.star X).map q
    let : HasLiftingProperty i.left (R.map r).left :=
      hi _ (dependentRlp r (property_star_map P X q hq))
    have lifts := (adj.hasLiftingProperty_iff i r).2 (HasLiftingProperty.over _ _)
    exact ((Over.forgetAdjStar X).hasLiftingProperty_iff (Q.map i) q).2 lifts

open SSet

/-- In a fixed slice, inner-anodyne-to-left-anodyne base change is detected
on the literal inner horns over that slice. -/
theorem leftAnodyne_slicePullback_iff_innerHornPullbacks {X Y : SSet.{u}} (p : X ⟶ Y) :
    (∀ ⦃A B : Over Y⦄ (i : A ⟶ B), innerAnodyneExtensions i.left →
      leftAnodyneExtensions ((Over.pullback p).map i).left) ↔
    (∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last (n + 2) →
      ∀ (b : (Δ[n + 2] : SSet.{u}) ⟶ Y),
        leftAnodyneExtensions ((Over.pullback p).map
          (Over.homMk (horn (n + 2) k).ι :
            Over.mk ((horn (n + 2) k).ι ≫ b) ⟶ Over.mk b)).left) := by
  refine (slicePullback_llp_iff_generators p innerHornInclusions leftFibrations).trans ⟨?_, ?_⟩
  · intro h n k hk hn b
    exact h _ (innerHornInclusions.intro k hk hn) b
  · intro h U V j hj b
    obtain @⟨n, k, hk, hn⟩ := hj
    exact h n k hk hn b

/-- A left-anodyne test for each inner horn pulled back along a left fibration
over the standard simplex suffices for all inner anodynes and left fibrations. -/
theorem leftAnodyne_pullback_of_innerAnodyne_of_leftFibrations_of_hornTests
    (hornTests : ∀ (n : ℕ) (k : Fin (n + 3)), 0 < k → k < Fin.last (n + 2) →
      ∀ ⦃T : SSet.{u}⦄ (q : T ⟶ Δ[n + 2]), leftFibrations q →
        leftAnodyneExtensions (pullback.snd (horn (n + 2) k).ι q))
    {A X Y : SSet.{u}} (f : A ⟶ Y) (p : X ⟶ Y)
    (hf : innerAnodyneExtensions f) (hp : leftFibrations p) :
    leftAnodyneExtensions (pullback.snd f p) := by
  have hs := (leftAnodyne_slicePullback_iff_innerHornPullbacks p).2 (by
    intro n k hk hn b
    let j := (horn (n + 2) k).ι
    let q := pullback.fst b p
    let i : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
    have hq : leftFibrations q :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback b p).flip hp
    let e := pullbackRightPullbackFstIso b p j
    have he : e.inv ≫ pullback.snd j q = ((Over.pullback p).map i).left := by
      apply pullback.hom_ext <;> simp [e, i, q, Over.pullback_map_left]
    change leftFibrations.llp ((Over.pullback p).map i).left
    rw [← he]
    exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _) (hornTests n k hk hn q hq))
  let i : Over.mk f ⟶ Over.mk (𝟙 Y) := Over.homMk f (by simp)
  have he : ((Over.pullback p).map i).left ≫ pullback.snd (𝟙 Y) p = pullback.snd f p := by
    simp [i, Over.pullback_map_left]
  change leftFibrations.llp _
  rw [← he]
  exact leftFibrations.llp.comp_mem _ _ (hs i hf) (leftFibrations.llp.of_isIso _)

end LeanFormalizations.Quasicategories
