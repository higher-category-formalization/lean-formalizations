module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Equivalence invariance of right-adjoint right-inverse adjunctions

Riehl–Verity, *Elements of ∞-Category Theory*, Exercise B.4.i, using the
essentially commutative square of B.3.8. Use the actual original square
isomorphism between the composites of left adjoints, its parallel
conjugate, and the actual composite counits. No extra invertibility
premise on a mate, and no strict identity-counit assumption, is needed.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

noncomputable section

universe w v u

namespace LeanFormalizations.CategoryTheory

variable {B : Type u} [Bicategory.{w, v} B]

private theorem isIso_whiskerRight_iff_of_inverse
    {a b c : B} {x y : a ⟶ b} (δ : x ⟶ y)
    (f : b ⟶ c) (g : c ⟶ b) (i : 𝟙 b ≅ f ≫ g) :
    IsIso (δ ▷ f) ↔ IsIso δ := by
  constructor
  · intro h
    let _ : IsIso (δ ▷ f) := h
    let _ : IsIso (δ ▷ (f ≫ g)) := by
      rw [whiskerRight_comp]
      infer_instance
    have hc : IsIso (δ ▷ 𝟙 b ≫ y ◁ i.hom) := by
      rw [← whisker_exchange δ i.hom]
      infer_instance
    let _ : IsIso (δ ▷ 𝟙 b) :=
      (isIso_comp_right_iff (δ ▷ 𝟙 b) (y ◁ i.hom)).mp hc
    rw [whiskerRight_id_symm δ]
    infer_instance
  · intro h
    let _ : IsIso δ := h
    infer_instance

private theorem isIso_whiskerLeft_iff_of_inverse
    {a b c : B} {x y : b ⟶ c} (δ : x ⟶ y)
    (f : a ⟶ b) (g : b ⟶ a) (i : g ≫ f ≅ 𝟙 b) :
    IsIso (f ◁ δ) ↔ IsIso δ := by
  constructor
  · intro h
    let _ : IsIso (f ◁ δ) := h
    let _ : IsIso ((g ≫ f) ◁ δ) := by
      rw [comp_whiskerLeft]
      infer_instance
    have hc : IsIso (i.hom ▷ x ≫ 𝟙 b ◁ δ) := by
      rw [← whisker_exchange i.hom δ]
      infer_instance
    let _ : IsIso (𝟙 b ◁ δ) :=
      (isIso_comp_left_iff (i.hom ▷ x) (𝟙 b ◁ δ)).mp hc
    rw [id_whiskerLeft_symm δ]
    infer_instance
  · intro h
    let _ : IsIso δ := h
    infer_instance

-- The counit identity for the actual conjugate; not an arbitrary
-- isomorphism between right adjoints.
private theorem conjugate_counit_comp
    {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (φ : l₂ ⟶ l₁) :
    (conjugateEquiv adj₁ adj₂ φ) ▷ l₂ ≫ adj₂.counit =
      r₁ ◁ φ ≫ adj₁.counit := by
  let τ : r₁ ≫ l₂ ⟶ 𝟙 b := r₁ ◁ φ ≫ adj₁.counit
  let γ : r₁ ⟶ 𝟙 b ≫ r₂ := (adj₂.homEquiv₂ (g := r₁) (h := 𝟙 b)) τ
  have hg : conjugateEquiv adj₁ adj₂ φ = γ ≫ (λ_ r₂).hom := by
    dsimp only [γ, τ]
    rw [conjugateEquiv_apply', Bicategory.Adjunction.homEquiv₂_apply, comp_whiskerRight,
      whisker_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hk : γ ▷ l₂ ≫ (α_ (𝟙 b) r₂ l₂).hom ≫
      𝟙 b ◁ adj₂.counit ≫ (ρ_ (𝟙 b)).hom = τ := by
    have h := (adj₂.homEquiv₂ (g := r₁) (h := 𝟙 b)).symm_apply_apply τ
    change (adj₂.homEquiv₂ (g := r₁) (h := 𝟙 b)).symm γ = τ at h
    rwa [Bicategory.Adjunction.homEquiv₂_symm_apply] at h
  calc
    _ = γ ▷ l₂ ≫ (λ_ r₂).hom ▷ l₂ ≫ adj₂.counit := by
      rw [hg, comp_whiskerRight, Category.assoc]
    _ = γ ▷ l₂ ≫ (α_ (𝟙 b) r₂ l₂).hom ≫ (λ_ (r₂ ≫ l₂)).hom ≫ adj₂.counit := by
      rw [leftUnitor_whiskerRight, Category.assoc]
    _ = γ ▷ l₂ ≫ (α_ (𝟙 b) r₂ l₂).hom ≫
        𝟙 b ◁ adj₂.counit ≫ (ρ_ (𝟙 b)).hom := by
      rw [← leftUnitor_naturality adj₂.counit, unitors_equal]
    _ = _ := hk

private theorem isIso_counit_iff_of_parallel_iso
    {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (φ : l₂ ≅ l₁) :
    IsIso adj₁.counit ↔ IsIso adj₂.counit := by
  calc
    IsIso adj₁.counit ↔ IsIso (r₁ ◁ φ.hom ≫ adj₁.counit) :=
      (isIso_comp_left_iff _ _).symm
    _ ↔ IsIso ((conjugateEquiv adj₁ adj₂ φ.hom) ▷ l₂ ≫ adj₂.counit) := by
      rw [conjugate_counit_comp]
    _ ↔ IsIso adj₂.counit := isIso_comp_left_iff _ _

private theorem isIso_counit_comp_left_equivalence
    {a b c : B} {l : b ⟶ c} {r : c ⟶ b}
    (e : Bicategory.Equivalence a b) (adj : l ⊣ r) :
    IsIso (e.adj.comp adj).counit ↔ IsIso adj.counit := by
  let _ : IsIso e.adj.counit := by
    change IsIso e.counit.hom
    infer_instance
  change IsIso (Bicategory.Adjunction.compCounit e.adj adj) ↔ IsIso adj.counit
  simp only [Bicategory.Adjunction.compCounit, bicategoricalComp, isIso_comp_left_iff]

private theorem isIso_counit_comp_right_equivalence
    {a b c : B} {l : a ⟶ b} {r : b ⟶ a}
    (adj : l ⊣ r) (e : Bicategory.Equivalence b c) :
    IsIso (adj.comp e.adj).counit ↔ IsIso adj.counit := by
  let _ : IsIso e.adj.counit := by
    change IsIso e.counit.hom
    infer_instance
  have hc : IsIso (adj.comp e.adj).counit ↔
      IsIso (e.inv ◁ adj.counit ▷ e.hom) := by
    change IsIso (Bicategory.Adjunction.compCounit adj e.adj) ↔ _
    simp only [Bicategory.Adjunction.compCounit, bicategoricalComp,
      isIso_comp_left_iff, isIso_comp_right_iff]
  exact hc.trans
    ((isIso_whiskerLeft_iff_of_inverse (adj.counit ▷ e.hom) e.inv e.hom e.unit.symm).trans
      (isIso_whiskerRight_iff_of_inverse adj.counit e.hom e.inv e.unit))

/-- The specified adjunctions in an equivalence square have invertible
counits simultaneously (RV B.4.i). The given square isomorphism is used
directly between the two composite left adjoints. -/
theorem rariCounitIso_equivalentAdjunctions
    {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (k : Bicategory.Equivalence a c) (h : Bicategory.Equivalence b d)
    (φ : k.hom ≫ l₂ ≅ l₁ ≫ h.hom) :
    IsIso adj₁.counit ↔ IsIso adj₂.counit :=
  (isIso_counit_comp_right_equivalence adj₁ h).symm.trans
    ((isIso_counit_iff_of_parallel_iso (adj₁.comp h.adj) (k.adj.comp adj₂) φ).trans
      (isIso_counit_comp_left_equivalence k adj₂))

/-- The horizontal equivalences may be given by any raw inverse data;
adjointification preserves their given forward arrows. No extra mate
or triangle assumption on the original square is required. -/
theorem rariCounitIso_of_horizontalInverseData
    {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    {k : a ⟶ c} {k' : c ⟶ a} {h : b ⟶ d} {h' : d ⟶ b}
    (ηk : 𝟙 a ≅ k ≫ k') (εk : k' ≫ k ≅ 𝟙 c)
    (ηh : 𝟙 b ≅ h ≫ h') (εh : h' ≫ h ≅ 𝟙 d)
    (φ : k ≫ l₂ ≅ l₁ ≫ h) :
    IsIso adj₁.counit ↔ IsIso adj₂.counit := by
  let ek : Bicategory.Equivalence a c := Bicategory.Equivalence.mkOfAdjointifyCounit ηk εk
  let eh : Bicategory.Equivalence b d := Bicategory.Equivalence.mkOfAdjointifyCounit ηh εh
  have hφ : ek.hom ≫ l₂ ≅ l₁ ≫ eh.hom := by
    change k ≫ l₂ ≅ l₁ ≫ h
    exact φ
  exact rariCounitIso_equivalentAdjunctions adj₁ adj₂ ek eh hφ

end LeanFormalizations.CategoryTheory

end

end
