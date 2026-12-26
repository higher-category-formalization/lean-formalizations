module

public import LeanFormalizations.CategoryTheory.PresheafCylinderUnions
public import Mathlib.AlgebraicTopology.ModelCategory.Basic

/-!
# Acyclic endpoint unions of exact presheaf cylinders

A single endpoint union is acyclic when the cylinder projections are weak
equivalences. For an acyclic boundary inclusion, adjoining the other endpoint
is a cobase change of that inclusion, so the joint union is acyclic as well.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

universe u v

namespace LeanFormalizations.PresheafCylinder

variable {C : Type u} [Category.{v} C]

/-- The actual union of one endpoint and the cylinder of the boundary is a
trivial cofibration. The endpoint sections and weak-equivalence projections
are those of the given cylinder. -/
theorem endpointUnion_trivialCofibration [ModelCategory C] [Adhesive C]
    (mono_cof : ∀ {X Y : C} {f : X ⟶ Y}, Mono f → Cofibration f)
    {A B X Y : C} {a : A ⟶ X} {b : B ⟶ Y} {j : A ⟶ B} {t : X ⟶ Y}
    {p : X ⟶ A} {q : Y ⟶ B} [Mono t] [WeakEquivalence p] [WeakEquivalence q]
    (h : IsPullback a j t b) (ha : a ≫ p = 𝟙 A) (hb : b ≫ q = 𝟙 B) :
    trivialCofibrations C (pushout.desc t b h.w) := by
  have : IsSplitMono a := .mk' ⟨p, ha⟩
  have : IsSplitMono b := .mk' ⟨q, hb⟩
  have : Cofibration a := mono_cof inferInstance
  have : WeakEquivalence (𝟙 A) := (weakEquivalence_iff _).2 ((weakEquivalences C).id_mem A)
  have : WeakEquivalence (𝟙 B) := (weakEquivalence_iff _).2 ((weakEquivalences C).id_mem B)
  have : WeakEquivalence a := weakEquivalence_of_postcomp_of_fac ha
  have : WeakEquivalence b := weakEquivalence_of_postcomp_of_fac hb
  have : WeakEquivalence (pushout.inr a j) := inferInstance
  have : Cofibration (pushout.desc t b h.w) := mono_cof (mono_union_of_isPullback h)
  have : WeakEquivalence (pushout.desc t b h.w) :=
    weakEquivalence_of_precomp_of_fac (pushout.inr_desc t b h.w)
  exact mem_trivialCofibrations _

private theorem attachSecondEndpoint_isPushout [HasPushouts C] [HasBinaryCoproducts C]
    {A B X : C} (a₀ a₁ : A ⟶ X) (j : A ⟶ B) :
    let incl : pushout a₀ j ⟶ pushout (coprod.desc a₀ a₁) (coprod.map j j) :=
      pushout.desc (pushout.inl _ _) (coprod.inl ≫ pushout.inr _ _) (by
        simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc] using
          (coprod.inl ≫= pushout.condition (f := coprod.desc a₀ a₁) (g := coprod.map j j)))
    IsPushout (a₁ ≫ pushout.inl a₀ j) j incl (coprod.inr ≫ pushout.inr _ _) := by
  dsimp only
  let i := pushout.inl a₀ j
  let k := pushout.inr a₀ j
  let l := pushout.inl (coprod.desc a₀ a₁) (coprod.map j j)
  let r := pushout.inr (coprod.desc a₀ a₁) (coprod.map j j)
  have e₀ : a₀ ≫ l = j ≫ coprod.inl ≫ r := by
    simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc] using
      (coprod.inl ≫= pushout.condition (f := coprod.desc a₀ a₁) (g := coprod.map j j))
  have e₁ : a₁ ≫ l = j ≫ coprod.inr ≫ r := by
    simpa only [coprod.inr_desc_assoc, coprod.inr_map_assoc] using
      (coprod.inr ≫= pushout.condition (f := coprod.desc a₀ a₁) (g := coprod.map j j))
  let m := pushout.desc l (coprod.inl ≫ r) e₀
  change IsPushout (a₁ ≫ i) j m (coprod.inr ≫ r)
  have hm : i ≫ m = l := pushout.inl_desc l _ e₀
  have hmk : k ≫ m = coprod.inl ≫ r := pushout.inr_desc l _ e₀
  have w : (a₁ ≫ i) ≫ m = j ≫ coprod.inr ≫ r := by rw [Category.assoc, hm, e₁]
  refine IsPushout.of_isColimit' ⟨w⟩ ?_
  let desc (s : PushoutCocone (a₁ ≫ i) j) :
      pushout (coprod.desc a₀ a₁) (coprod.map j j) ⟶ s.pt :=
    pushout.desc (i ≫ s.inl) (coprod.desc (k ≫ s.inl) s.inr) (by
      apply coprod.hom_ext
      · simp only [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc]
        simpa only [Category.assoc] using (pushout.condition (f := a₀) (g := j) =≫ s.inl)
      · simp only [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc]
        simpa only [Category.assoc] using s.condition)
  have facl (s : PushoutCocone (a₁ ≫ i) j) : l ≫ desc s = i ≫ s.inl :=
    pushout.inl_desc _ _ _
  have facr (s : PushoutCocone (a₁ ≫ i) j) : r ≫ desc s = coprod.desc (k ≫ s.inl) s.inr :=
    pushout.inr_desc _ _ _
  refine PushoutCocone.IsColimit.mk w desc ?_ ?_ ?_
  · intro s
    apply pushout.hom_ext
    · rw [← Category.assoc, hm, facl]
    · rw [← Category.assoc, hmk, Category.assoc, facr, coprod.inl_desc]
  · intro s
    rw [Category.assoc, facr, coprod.inr_desc]
  · intro s g h₀ h₁
    apply pushout.hom_ext
    · rw [facl, ← h₀, ← Category.assoc, hm]
    · rw [facr]
      apply coprod.hom_ext
      · rw [coprod.inl_desc, ← h₀, ← Category.assoc k m g, hmk, Category.assoc]
      · rw [coprod.inr_desc, ← Category.assoc, h₁]

/-- On an acyclic boundary inclusion, the actual joint endpoint union is
a trivial cofibration. Its first endpoint is the single-endpoint union;
adjoining the other is a cobase change of the given inclusion. -/
theorem boundaryUnion_trivialCofibration [ModelCategory C] [Adhesive C] [FinitaryExtensive C]
    (mono_cof : ∀ {X Y : C} {f : X ⟶ Y}, Mono f → Cofibration f)
    {A B X Y : C} {a₀ a₁ : A ⟶ X} {b₀ b₁ : B ⟶ Y} {j : A ⟶ B} {t : X ⟶ Y}
    {p : X ⟶ A} {q : Y ⟶ B} [Mono t] [Mono (coprod.desc b₀ b₁)]
    [WeakEquivalence p] [WeakEquivalence q] (hj : trivialCofibrations C j)
    (h₀ : IsPullback a₀ j t b₀) (h₁ : IsPullback a₁ j t b₁)
    (ha : a₀ ≫ p = 𝟙 A) (hb : b₀ ≫ q = 𝟙 B) :
    trivialCofibrations C
      (pushout.desc t (coprod.desc b₀ b₁) (isPullback_coprod_desc h₀ h₁).w) := by
  let h := isPullback_coprod_desc h₀ h₁
  let d := pushout.desc t (coprod.desc b₀ b₁) h.w
  let c := pushout.desc t b₀ h₀.w
  have hP := attachSecondEndpoint_isPushout a₀ a₁ j
  let m := pushout.desc
    (pushout.inl (coprod.desc a₀ a₁) (coprod.map j j))
    (coprod.inl ≫ pushout.inr _ _) (by
      simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc] using
      (coprod.inl ≫= pushout.condition (f := coprod.desc a₀ a₁) (g := coprod.map j j)))
  have hm : trivialCofibrations C m := MorphismProperty.of_isPushout hP hj
  have hc : trivialCofibrations C c := endpointUnion_trivialCofibration mono_cof h₀ ha hb
  have fac : m ≫ d = c := by
    apply pushout.hom_ext
    · simp [m, d, c]
    · simp [m, d, c]
  exact ⟨(mono_cof (mono_cylinderBoundaryUnion h₀ h₁)).mem,
    (weakEquivalences C).of_precomp m d hm.2 (fac.symm ▸ hc.2)⟩

end LeanFormalizations.PresheafCylinder
