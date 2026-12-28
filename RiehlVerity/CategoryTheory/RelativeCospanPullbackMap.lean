module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Actual relative cospan pullback comparison

Riehl–Verity, Elements of ∞-Category Theory, Proposition C.1.12.
For a class of maps stable under composition and base change, the original
map between pullbacks of two commuting cospans lies in the class when the
left vertical map and the actual right relative comparison lie in the class.
There need not be pullbacks of arbitrary maps in the ambient category;
only the four indicated pullbacks are used.
-/

public section

open CategoryTheory Limits MorphismProperty

universe u v

namespace LeanFormalizations.CategoryTheory

variable {D : Type u} [Category.{v} D]

/-- An actual relative cospan comparison factors into the base change of the
right relative comparison followed by the base change of the left vertical
map. In particular this applies to fibrations and trivial fibrations. -/
theorem relativeCospanPullbackMap_mem
    (P : MorphismProperty D) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    {X A B X' A' B' : D}
    (g : X ⟶ A) (f : B ⟶ A) (g' : X' ⟶ A') (f' : B' ⟶ A')
    (r : X ⟶ X') (p : A ⟶ A') (q : B ⟶ B')
    (eg : g ≫ p = r ≫ g') (ef : f ≫ p = q ≫ f')
    [HasPullback g f] [HasPullback g' f'] [HasPullback p f']
    [HasPullback r (pullback.fst g' f')]
    (hr : P r) (hz : P (pullback.lift f q ef)) :
    P (pullback.map g f g' f' r q p eg ef) := by
  let z : B ⟶ pullback p f' := pullback.lift f q ef
  let t : pullback g f ⟶ pullback g' f' :=
    pullback.map g f g' f' r q p eg ef
  let mX := pullback.fst r (pullback.fst g' f')
  let m := pullback.snd r (pullback.fst g' f')
  have outerR : IsPullback mX (m ≫ pullback.snd g' f') (g ≫ p) f' := by
    rw [eg]
    exact (IsPullback.of_hasPullback r (pullback.fst g' f')).paste_vert
      (IsPullback.of_hasPullback g' f')
  let k : pullback r (pullback.fst g' f') ⟶ pullback p f' :=
    pullback.lift (mX ≫ g) (m ≫ pullback.snd g' f')
      (by simpa only [Category.assoc] using outerR.w)
  have hkfst : k ≫ pullback.fst p f' = mX ≫ g := by simp [k]
  have hksnd : k ≫ pullback.snd p f' = m ≫ pullback.snd g' f' := by simp [k]
  have outerR' : IsPullback mX (k ≫ pullback.snd p f') (g ≫ p) f' := by
    rw [hksnd]
    exact outerR
  have right : IsPullback mX k g (pullback.fst p f') :=
    outerR'.of_bot hkfst.symm (IsPullback.of_hasPullback p f')
  have htX : t ≫ pullback.fst g' f' = pullback.fst g f ≫ r := by simp [t]
  have htB : t ≫ pullback.snd g' f' = pullback.snd g f ≫ q := by simp [t]
  let u : pullback g f ⟶ pullback r (pullback.fst g' f') :=
    pullback.lift (pullback.fst g f) t htX.symm
  have huX : u ≫ mX = pullback.fst g f := by simp [u, mX]
  have hum : u ≫ m = t := by simp [u, m]
  have hzX : z ≫ pullback.fst p f' = f := by simp [z]
  have hzB : z ≫ pullback.snd p f' = q := by simp [z]
  have uk : u ≫ k = pullback.snd g f ≫ z := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hkfst, hzX]
      rw [← Category.assoc, huX, pullback.condition]
    · simp only [Category.assoc, hksnd, hzB]
      rw [← Category.assoc, hum, htB]
  have outerL : IsPullback (u ≫ mX) (pullback.snd g f) g (z ≫ pullback.fst p f') := by
    rw [huX, hzX]
    exact IsPullback.of_hasPullback g f
  have left : IsPullback u (pullback.snd g f) k z :=
    outerL.of_right uk right
  have hu : P u := P.of_isPullback left.flip hz
  have hm : P m := P.of_isPullback (IsPullback.of_hasPullback r (pullback.fst g' f')) hr
  change P t
  rw [← hum]
  exact P.comp_mem _ _ hu hm

end LeanFormalizations.CategoryTheory
