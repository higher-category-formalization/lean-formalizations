module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# One-sided adjoint transposition as a case of mates

Riehl–Verity, Elements of ∞-Category Theory, Exercise B.3.i.
The domain-side transposition uses the well-typed variance of (B.3.2)
as documented in the source erratum, and both unit identities are literal.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace LeanFormalizations.CategoryTheory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- The codomain-side adjoint transpose, using the identity adjunction on
the source object of the two probe arrows. -/
theorem codomainTranspose_asMate (adj : l ⊣ r)
    {z : B} {x : z ⟶ a} {y : z ⟶ b} (σ : x ≫ l ⟶ y) :
    (λ_ x).inv ≫ mateEquiv (Adjunction.id z) adj (σ ≫ (λ_ y).inv) =
      adj.homEquiv₂ σ := by
  rw [mateEquiv_apply', Adjunction.homEquiv₂_apply]
  dsimp [Adjunction.id]
  bicategory

/-- The domain-side adjoint transpose in the well-typed direction:
a cell g⇒l≫h corresponds to a cell r≫g⇒h. The bottom adjunction
in the mate square is the identity on the common codomain. -/
theorem domainTranspose_asMate (adj : l ⊣ r)
    {z : B} {g : a ⟶ z} {h : b ⟶ z} (δ : g ⟶ l ≫ h) :
    mateEquiv adj (Adjunction.id z) ((ρ_ g).hom ≫ δ) ≫ (ρ_ h).hom =
      adj.homEquiv₁ δ := by
  rw [mateEquiv_apply', Adjunction.homEquiv₁_apply]
  dsimp [Adjunction.id]
  bicategory

/-- In particular the direction from r≫g⇒h to g⇒l≫h is the inverse
mate correspondence after the very same boundary identifications. -/
theorem domainTranspose_asMate_inverse (adj : l ⊣ r)
    {z : B} {g : a ⟶ z} {h : b ⟶ z} (γ : r ≫ g ⟶ h) :
    (ρ_ g).hom ≫ adj.homEquiv₁.symm γ =
      (mateEquiv adj (Adjunction.id z)).symm (γ ≫ (ρ_ h).inv) := by
  apply (mateEquiv adj (Adjunction.id z)).injective
  rw [Equiv.apply_symm_apply]
  apply (cancel_mono (ρ_ h).hom).mp
  rw [domainTranspose_asMate, Equiv.apply_symm_apply]
  simp

/-- The supplied unit is the mate of the identity on the left adjoint,
written in the square with the source identity adjunction. Its only
boundary correction is the indicated left unitor on the identity arrow. -/
theorem unit_mate_identityLeft (adj : l ⊣ r) :
    mateEquiv (Adjunction.id a) adj (𝟙 ((𝟙 a) ≫ l)) =
      (λ_ (𝟙 a)).hom ≫ adj.unit := by
  have h := codomainTranspose_asMate adj (x := 𝟙 a) (y := l) (λ_ l).hom
  have hu : adj.homEquiv₂ (λ_ l).hom = adj.unit := by
    rw [Adjunction.homEquiv₂_apply]
    bicategory
  rw [Iso.hom_inv_id, hu] at h
  apply (cancel_epi (λ_ (𝟙 a)).inv).mp
  simpa using h

/-- The same supplied unit is also paired with the identity on the
right adjoint: the unit square has the identity adjunction on the
common source object at the other edge. -/
theorem unit_mate_identityRight (adj : l ⊣ r) :
    mateEquiv adj (Adjunction.id a) ((ρ_ (𝟙 a)).hom ≫ adj.unit) =
      𝟙 (r ≫ 𝟙 a) := by
  have h := domainTranspose_asMate adj (g := 𝟙 a) (h := r) adj.unit
  have hu : adj.homEquiv₁ adj.unit = (ρ_ r).hom := by
    rw [Adjunction.homEquiv₁_apply]
    calc
      _ = rightZigzag adj.unit adj.counit ≫ (λ_ r).hom := by bicategory
      _ = _ := by rw [adj.right_triangle]; simp
  rw [hu] at h
  apply (cancel_mono (ρ_ r).hom).mp
  simpa using h

end LeanFormalizations.CategoryTheory

end
