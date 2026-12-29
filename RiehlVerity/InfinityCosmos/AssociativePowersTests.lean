module

import RiehlVerity.InfinityCosmos.AssociativePowers

/-!
# Associativity on chosen functors and threefold product weights

Obtain the intermediate universal properties by restriction.
Neither of the last two tests assumes a tensor or cotensor by a product.
-/

open CategoryTheory Bicategory SimplicialCategory
open scoped MonoidalCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.AssociativePowersTests

open HomotopyTwoCategory AbsoluteLifting DiagramLimits AssociativePowers

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {I J P : SSet.{v}} {A X : C}

local notation "δ" W:max => SimplicialCotensor.diagonal (K.cotensor W A)

local notation "Tensor" W:max x:max y:max =>
  (∃ η : ofHom (x ≫ δ W) ⟶ ofHom y ≫ ofHom (δ W),
    DiagramLimits.IsColimit K W A (ofHom (x ≫ δ W)) (ofHom y) η)
local notation "Cotensor" W:max x:max y:max =>
  (∃ ρ : ofHom y ≫ ofHom (δ W) ⟶ ofHom (x ≫ δ W),
    DiagramLimits.IsLimit K W A (ofHom (x ≫ δ W)) (ofHom y) ρ)

section Functors

variable {f g r : A ⟶ A}

private theorem applyL (a : X ⟶ A)
    (η : ofHom (δ I) ⟶ ofHom f ≫ ofHom (δ I))
    (h : IsColimit K I A (ofHom (δ I)) (ofHom f) η) : Tensor I a (a ≫ f) := by
  obtain ⟨H⟩ := h
  exact ⟨_, ⟨restrictLeft H (ofHom a)⟩⟩

private theorem applyR (a : X ⟶ A)
    (ρ : ofHom f ≫ ofHom (δ I) ⟶ ofHom (δ I))
    (h : IsLimit K I A (ofHom (δ I)) (ofHom f) ρ) : Cotensor I a (a ≫ f) := by
  obtain ⟨H⟩ := h
  exact ⟨_, ⟨restrictRight H (ofHom a)⟩⟩

theorem tensorFunctors
    (η : ofHom (δ I) ⟶ ofHom f ≫ ofHom (δ I))
    (θ : ofHom (δ J) ⟶ ofHom g ≫ ofHom (δ J))
    (τ : ofHom (δ (I ⊗ J)) ⟶ ofHom r ≫ ofHom (δ (I ⊗ J)))
    (h : IsColimit K I A (ofHom (δ I)) (ofHom f) η)
    (k : IsColimit K J A (ofHom (δ J)) (ofHom g) θ)
    (p : IsColimit K (I ⊗ J) A (ofHom (δ (I ⊗ J))) (ofHom r) τ) :
    Nonempty (ofHom (g ≫ f) ≅ ofHom r) ∧ Nonempty (ofHom r ≅ ofHom (f ≫ g)) := by
  simpa only [Category.id_comp] using tensors K
    (applyL K (𝟙 A) η h) (applyL K (𝟙 A ≫ f) θ k)
    (applyL K (𝟙 A) θ k) (applyL K (𝟙 A ≫ g) η h) (applyL K (𝟙 A) τ p)

theorem cotensorFunctors
    (η : ofHom f ≫ ofHom (δ I) ⟶ ofHom (δ I))
    (θ : ofHom g ≫ ofHom (δ J) ⟶ ofHom (δ J))
    (τ : ofHom r ≫ ofHom (δ (I ⊗ J)) ⟶ ofHom (δ (I ⊗ J)))
    (h : IsLimit K I A (ofHom (δ I)) (ofHom f) η)
    (k : IsLimit K J A (ofHom (δ J)) (ofHom g) θ)
    (p : IsLimit K (I ⊗ J) A (ofHom (δ (I ⊗ J))) (ofHom r) τ) :
    Nonempty (ofHom (g ≫ f) ≅ ofHom r) ∧ Nonempty (ofHom r ≅ ofHom (f ≫ g)) := by
  simpa only [Category.id_comp] using cotensors K
    (applyR K (𝟙 A) η h) (applyR K (𝟙 A ≫ f) θ k)
    (applyR K (𝟙 A) θ k) (applyR K (𝟙 A ≫ g) η h) (applyR K (𝟙 A) τ p)

end Functors

variable {a b c d : X ⟶ A}

theorem three (h : Tensor I a b) (k : Tensor J b c) (m : Tensor P c d) :
    Tensor (I ⊗ (J ⊗ P)) a d :=
  tensorProduct K (MonoidalCategory.associator I J P).symm
    (tensorProduct K (Iso.refl _) h k) m

theorem cothree (h : Cotensor I a b) (k : Cotensor J b c) (m : Cotensor P c d) :
    Cotensor (I ⊗ (J ⊗ P)) a d :=
  cotensorProduct K (MonoidalCategory.associator I J P).symm
    (cotensorProduct K (Iso.refl _) h k) m

end LeanFormalizations.InfinityCosmos.AssociativePowersTests
