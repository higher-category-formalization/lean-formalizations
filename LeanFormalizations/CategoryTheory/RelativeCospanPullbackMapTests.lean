module

import LeanFormalizations.CategoryTheory.RelativeCospanPullbackMap
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

open CategoryTheory Limits MorphismProperty LeanFormalizations.CategoryTheory

namespace RelativeCospanPullbackMapTests

noncomputable section

-- Local test class, independent of a global model structure in Type.
private abbrev S : MorphismProperty (Type) := fun _ _ f ↦ Function.Surjective f

local instance : MorphismProperty.IsStableUnderBaseChange S where
  of_isPullback := by
    intro X Y Y' B f g f' g' sq hg x
    obtain ⟨y, hy⟩ := hg (f x)
    obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback sq y x hy
    exact ⟨z, hz⟩

local instance : MorphismProperty.IsStableUnderComposition S where
  comp_mem f g hf hg := by
    intro z
    obtain ⟨y, hy⟩ := hg z
    obtain ⟨x, hx⟩ := hf y
    refine ⟨x, ?_⟩
    change g (f x) = z
    rw [hx, hy]

private theorem exists_pb {X Y B : Type} (f : X ⟶ B) (g : Y ⟶ B)
    (x : X) (y : Y) (h : f x = g y) :
    ∃ a : pullback f g, pullback.fst f g a = x ∧ pullback.snd f g a = y :=
  Types.exists_of_isPullback (IsPullback.of_hasPullback f g) x y h

private theorem map_fst_apply {X A B X' A' B' : Type}
    (g : X ⟶ A) (f : B ⟶ A) (g' : X' ⟶ A') (f' : B' ⟶ A')
    (r : X ⟶ X') (p : A ⟶ A') (q : B ⟶ B')
    (eg : g ≫ p = r ≫ g') (ef : f ≫ p = q ≫ f') (x : pullback g f) :
    pullback.fst g' f' (pullback.map g f g' f' r q p eg ef x) =
      r (pullback.fst g f x) := by
  simpa only [types_comp_apply] using
    (types_congr_hom (show pullback.map g f g' f' r q p eg ef ≫ pullback.fst g' f' =
      pullback.fst g f ≫ r by simp) x)

private theorem map_snd_apply {X A B X' A' B' : Type}
    (g : X ⟶ A) (f : B ⟶ A) (g' : X' ⟶ A') (f' : B' ⟶ A')
    (r : X ⟶ X') (p : A ⟶ A') (q : B ⟶ B')
    (eg : g ≫ p = r ≫ g') (ef : f ≫ p = q ≫ f') (x : pullback g f) :
    pullback.snd g' f' (pullback.map g f g' f' r q p eg ef x) =
      q (pullback.snd g f x) := by
  simpa only [types_comp_apply] using
    (types_congr_hom (show pullback.map g f g' f' r q p eg ef ≫ pullback.snd g' f' =
      pullback.snd g f ≫ q by simp) x)

private theorem lift_fst_apply {X Y B A : Type} {f : X ⟶ B} {g : Y ⟶ B}
    (a : A ⟶ X) (b : A ⟶ Y) (h : a ≫ f = b ≫ g) (x : A) :
    pullback.fst f g (pullback.lift a b h x) = a x := by
  simpa only [types_comp_apply] using
    (types_congr_hom (show pullback.lift a b h ≫ pullback.fst f g = a by simp) x)

private theorem lift_snd_apply {X Y B A : Type} {f : X ⟶ B} {g : Y ⟶ B}
    (a : A ⟶ X) (b : A ⟶ Y) (h : a ≫ f = b ≫ g) (x : A) :
    pullback.snd f g (pullback.lift a b h x) = b x := by
  simpa only [types_comp_apply] using
    (types_congr_hom (show pullback.lift a b h ≫ pullback.snd f g = b by simp) x)

-- Moving positive: both top legs and both outside vertical maps forget
-- independent Bool labels. The comparison retains the shared base label.
private def forgetLabel : Bool × Bool ⟶ Bool := TypeCat.ofHom Prod.fst

private abbrev tPos :
    pullback forgetLabel forgetLabel ⟶ pullback (𝟙 Bool) (𝟙 Bool) :=
  pullback.map forgetLabel forgetLabel (𝟙 Bool) (𝟙 Bool)
    forgetLabel forgetLabel (𝟙 Bool) rfl rfl

private theorem relativePos :
    S (pullback.lift (f := 𝟙 Bool) (g := 𝟙 Bool) forgetLabel forgetLabel rfl) := by
  intro y
  let b := pullback.fst (𝟙 Bool) (𝟙 Bool) y
  have h : b = pullback.snd (𝟙 Bool) (𝟙 Bool) y := by
    simpa only [b, types_comp_apply, types_id_apply] using types_congr_hom
      (show pullback.fst (𝟙 Bool) (𝟙 Bool) ≫ 𝟙 Bool =
        pullback.snd (𝟙 Bool) (𝟙 Bool) ≫ 𝟙 Bool from pullback.condition) y
  refine ⟨(b,false), ?_⟩
  apply Types.ext_of_isPullback (IsPullback.of_hasPullback (𝟙 Bool) (𝟙 Bool))
  · rw [lift_fst_apply]
    rfl
  · rw [lift_snd_apply]
    exact h

example : S tPos :=
  relativeCospanPullbackMap_mem S forgetLabel forgetLabel (𝟙 Bool) (𝟙 Bool)
    forgetLabel (𝟙 Bool) forgetLabel rfl rfl
    (fun b ↦ ⟨(b,false), rfl⟩) relativePos

example (x : pullback forgetLabel forgetLabel) :
    pullback.fst (𝟙 Bool) (𝟙 Bool) (tPos x) =
      (pullback.fst forgetLabel forgetLabel x).1 ∧
    pullback.snd (𝟙 Bool) (𝟙 Bool) (tPos x) =
      (pullback.snd forgetLabel forgetLabel x).1 :=
  ⟨map_fst_apply _ _ _ _ _ _ _ _ _ x, map_snd_apply _ _ _ _ _ _ _ _ _ x⟩

-- Distinct labels give different original source points with the same image.
example : ¬ Function.Injective tPos := by
  intro hinj
  obtain ⟨x,hx, hx'⟩ := exists_pb forgetLabel forgetLabel
    (false,false) (false,false) rfl
  obtain ⟨y,hy, hy'⟩ := exists_pb forgetLabel forgetLabel
    (false,true) (false,false) rfl
  have h : tPos x = tPos y := by
    apply Types.ext_of_isPullback (IsPullback.of_hasPullback (𝟙 Bool) (𝟙 Bool))
    · rw [show pullback.fst (𝟙 Bool) (𝟙 Bool) (tPos x) =
        forgetLabel (pullback.fst forgetLabel forgetLabel x) from
          map_fst_apply _ _ _ _ _ _ _ _ _ x,
        show pullback.fst (𝟙 Bool) (𝟙 Bool) (tPos y) =
        forgetLabel (pullback.fst forgetLabel forgetLabel y) from
          map_fst_apply _ _ _ _ _ _ _ _ _ y, hx, hy]
      rfl
    · rw [show pullback.snd (𝟙 Bool) (𝟙 Bool) (tPos x) =
        forgetLabel (pullback.snd forgetLabel forgetLabel x) from
          map_snd_apply _ _ _ _ _ _ _ _ _ x,
        show pullback.snd (𝟙 Bool) (𝟙 Bool) (tPos y) =
        forgetLabel (pullback.snd forgetLabel forgetLabel y) from
          map_snd_apply _ _ _ _ _ _ _ _ _ y, hx', hy']
  have hxy := congrArg (fun a : pullback forgetLabel forgetLabel ↦
    (pullback.fst forgetLabel forgetLabel a).2) (hinj h)
  rw [hx, hy] at hxy
  exact Bool.false_ne_true hxy

private abbrev One := PUnit.{1}
private def constOne : Bool ⟶ One := TypeCat.ofHom fun _ ↦ PUnit.unit
private def atFalse : One ⟶ Bool := TypeCat.ofHom fun _ ↦ false

example : ¬ S atFalse := by
  intro h
  obtain ⟨x, hx⟩ := h true
  exact Bool.false_ne_true hx

-- Removing the left vertical premise: the actual right comparison is still
-- surjective, yet the original cospan comparison misses the true vertex.
private abbrev tLeft :
    pullback (𝟙 One) (𝟙 One) ⟶ pullback constOne (𝟙 One) :=
  pullback.map (𝟙 One) (𝟙 One) constOne (𝟙 One)
    atFalse (𝟙 One) (𝟙 One) (by ext b) rfl

example : S (pullback.lift (f := 𝟙 One) (g := 𝟙 One) (𝟙 One) (𝟙 One) rfl) := by
  intro y
  refine ⟨PUnit.unit, ?_⟩
  apply Types.ext_of_isPullback (IsPullback.of_hasPullback (𝟙 One) (𝟙 One))
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

example : ¬ S tLeft := by
  intro hs
  obtain ⟨y, hy, _⟩ := exists_pb constOne (𝟙 One) true PUnit.unit rfl
  obtain ⟨x, h⟩ := hs y
  have he : false = pullback.fst constOne (𝟙 One) y := by
    rw [← h]
    exact (map_fst_apply (𝟙 One) (𝟙 One) constOne (𝟙 One)
      atFalse (𝟙 One) (𝟙 One) _ rfl x).symm
  exact Bool.false_ne_true (he.trans hy)

-- Removing instead the right relative premise: the original left vertical
-- map is an identity, but the right relative comparison misses true.
private abbrev tRight :
    pullback (𝟙 One) (𝟙 One) ⟶ pullback (𝟙 One) constOne :=
  pullback.map (𝟙 One) (𝟙 One) (𝟙 One) constOne
    (𝟙 One) atFalse (𝟙 One) rfl (by ext b)

example : S (𝟙 One) := fun x ↦ ⟨x,rfl⟩

example : ¬ S (pullback.lift (f := 𝟙 One) (g := constOne)
    (𝟙 One) atFalse (by ext b)) := by
  intro hs
  obtain ⟨y, _, hy⟩ := exists_pb (𝟙 One) constOne PUnit.unit true rfl
  obtain ⟨x, h⟩ := hs y
  have he : false = pullback.snd (𝟙 One) constOne y := by
    rw [← h]
    exact (lift_snd_apply (𝟙 One) atFalse _ x).symm
  exact Bool.false_ne_true (he.trans hy)

example : ¬ S tRight := by
  intro hs
  obtain ⟨y, _, hy⟩ := exists_pb (𝟙 One) constOne PUnit.unit true rfl
  obtain ⟨x, h⟩ := hs y
  have he : false = pullback.snd (𝟙 One) constOne y := by
    rw [← h]
    exact (map_snd_apply (𝟙 One) (𝟙 One) (𝟙 One) constOne
      (𝟙 One) (𝟙 One) atFalse rfl _ x).symm
  exact Bool.false_ne_true (he.trans hy)

end

end RelativeCospanPullbackMapTests
