module

public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Extensive

/-!
# Endpoint unions of a presheaf cylinder

Cisinski, *Higher Categories and Homotopical Algebra*, Remark 2.4.9.
Adhesivity gives the union map for a pullback of monos. Binary extensivity
assembles the two endpoint pullbacks into the joint endpoint pullback.
The resulting inclusions are the actual pushout maps used in relative
cylinders.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace LeanFormalizations.PresheafCylinder

/-- The pushout union of two subobjects along their prescribed pullback
maps monomorphically to the ambient object, in particular for presheaves. -/
theorem mono_union_of_isPullback {C : Type u} [Category.{v} C] [Adhesive C]
    {U A B X : C} {i : U ⟶ A} {j : U ⟶ B} [HasPushout i j]
    {f : A ⟶ X} {g : B ⟶ X} [Mono f] [Mono g] (h : IsPullback i j f g) :
    Mono (pushout.desc f g h.w) := by
  let P := IsPushout.of_hasPushout i j
  have eq : P.desc f g h.w = pushout.desc f g h.w := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc]
      exact P.inl_desc f g h.w
    · rw [pushout.inr_desc]
      exact P.inr_desc f g h.w
  rw [← eq]
  exact IsPushout.desc_mono_of_isPullback P h

/-- The coproduct of the two pullbacks of endpoint maps along the same
map is the pullback of their coproduct map into the shared target. -/
theorem isPullback_coprod_desc {C : Type u} [Category.{v} C] [FinitaryExtensive C]
    [HasPullbacks C] {A₀ A₁ B₀ B₁ X Y : C}
    {j₀ : A₀ ⟶ B₀} {j₁ : A₁ ⟶ B₁} {t : X ⟶ Y}
    {a₀ : A₀ ⟶ X} {a₁ : A₁ ⟶ X} {b₀ : B₀ ⟶ Y} {b₁ : B₁ ⟶ Y}
    (h₀ : IsPullback a₀ j₀ t b₀) (h₁ : IsPullback a₁ j₁ t b₁) :
    IsPullback (coprod.desc a₀ a₁) (coprod.map j₀ j₁) t (coprod.desc b₀ b₁) := by
  let b := coprod.desc b₀ b₁
  let l : A₀ ⟶ pullback t b := pullback.lift a₀ (j₀ ≫ coprod.inl) (by
    simpa only [b, Category.assoc, coprod.inl_desc] using h₀.w)
  let r : A₁ ⟶ pullback t b := pullback.lift a₁ (j₁ ≫ coprod.inr) (by
    simpa only [b, Category.assoc, coprod.inr_desc] using h₁.w)
  have hl : IsPullback l j₀ (pullback.snd t b) coprod.inl :=
    IsPullback.of_right
      (by simpa only [l, pullback.lift_fst, b, coprod.inl_desc] using h₀)
      (pullback.lift_snd ..) (IsPullback.of_hasPullback t b)
  have hr : IsPullback r j₁ (pullback.snd t b) coprod.inr :=
    IsPullback.of_right
      (by simpa only [r, pullback.lift_fst, b, coprod.inr_desc] using h₁)
      (pullback.lift_snd ..) (IsPullback.of_hasPullback t b)
  let lower : BinaryCofan B₀ B₁ := BinaryCofan.mk coprod.inl coprod.inr
  let upper : BinaryCofan A₀ A₁ := BinaryCofan.mk l r
  have vk := (BinaryCofan.isVanKampen_iff lower).1
    (FinitaryExtensive.van_kampen' lower (coprodIsCoprod B₀ B₁)) (X' := A₀) (Y' := A₁)
  obtain ⟨hc⟩ := (vk upper j₀ j₁ (pullback.snd t b) hl.w.symm hr.w.symm).2 ⟨hl, hr⟩
  let hcoprod := coprodIsCoprod A₀ A₁
  let e := hcoprod.coconePointUniqueUpToIso hc
  have he₀ : coprod.inl ≫ e.hom = l :=
    hcoprod.comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.left⟩
  have he₁ : coprod.inr ≫ e.hom = r :=
    hcoprod.comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.right⟩
  have hf : e.hom ≫ pullback.fst t b = coprod.desc a₀ a₁ := by
    apply coprod.hom_ext <;>
      simp only [← Category.assoc, he₀, he₁, l, r, pullback.lift_fst, coprod.inl_desc,
        coprod.inr_desc]
  have hg : e.hom ≫ pullback.snd t b = coprod.map j₀ j₁ := by
    apply coprod.hom_ext <;>
      simp only [← Category.assoc, he₀, he₁, l, r, pullback.lift_snd, coprod.inl_map,
        coprod.inr_map]
  exact IsPullback.of_iso_pullback
    ⟨by rw [← hf, ← hg, Category.assoc, Category.assoc, pullback.condition]⟩ e hf hg

/-- Under the two endpoint pullback axioms of an exact cylinder, the
joint endpoint union enters the actual cylinder by a monomorphism. -/
theorem mono_cylinderBoundaryUnion {C : Type u} [Category.{v} C] [FinitaryExtensive C]
    [Adhesive C] [HasPullbacks C] [HasPushouts C] {A B X Y : C}
    {j : A ⟶ B} {t : X ⟶ Y}
    {a₀ a₁ : A ⟶ X} {b₀ b₁ : B ⟶ Y} [Mono t] [Mono (coprod.desc b₀ b₁)]
    (h₀ : IsPullback a₀ j t b₀) (h₁ : IsPullback a₁ j t b₁) :
    Mono (pushout.desc t (coprod.desc b₀ b₁) (isPullback_coprod_desc h₀ h₁).w) :=
  mono_union_of_isPullback (isPullback_coprod_desc h₀ h₁)

end LeanFormalizations.PresheafCylinder
