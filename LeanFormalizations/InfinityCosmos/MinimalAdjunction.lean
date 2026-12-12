module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Minimal adjunction data

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 2.1.11, used in
Exercise 3.6.iii. We work in any bicategory. Interchange identifies the
two ways of acting on the unit by the triangle automorphisms and hence
also by their inverses. This lets us correct the counit by the inverse
left triangle composite and prove both triangle identities while keeping
the unit fixed. The unit and candidate counit need not be invertible.

The proof uses Mathlib's
[triangle composites and adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L49-L97)
and follows its method of isolating interchange in the proof of
`rightZigzag_idempotent_of_left_triangle`, by Yuma Mizuno and Fernando
Chu (copyright (c) 2023 Yuma Mizuno). We use the
[whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L119)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno) and the
[bicategory tactic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Tactic/CategoryTheory/Bicategory/Basic.lean#L39-L56)
by Yuma Mizuno (copyright (c) 2024 Yuma Mizuno). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.MinimalAdjunction

noncomputable section

variable {D : Type u} [Bicategory.{w, v} D] {A B : D} {f : A ⟶ B} {g : B ⟶ A}
    (η : 𝟙 A ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 B)

/-- The first triangle composite, normalized to an automorphism of f. -/
def leftIso [IsIso (leftZigzag η ε)] : f ≅ f :=
  (λ_ f).symm ≪≫ asIso (leftZigzag η ε) ≪≫ ρ_ f

/-- The second triangle composite, normalized to an automorphism of g. -/
def rightIso [IsIso (rightZigzag η ε)] : g ≅ g :=
  (ρ_ g).symm ≪≫ asIso (rightZigzag η ε) ≪≫ λ_ g

/-- Correct the counit by the inverse of the first triangle composite. -/
def correctedCounit [IsIso (leftZigzag η ε)] : g ≫ f ⟶ 𝟙 B :=
  g ◁ (leftIso η ε).inv ≫ ε

variable [IsIso (leftZigzag η ε)] [IsIso (rightZigzag η ε)]

/-- The two normalized composites have the same action on the unit
by interchange of the unit with itself. -/
theorem unit_leftIso_hom :
    η ≫ (leftIso η ε).hom ▷ g = η ≫ f ◁ (rightIso η ε).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 A ◁ η ≫ η ▷ (f ≫ g)) ⊗≫ f ◁ ε ▷ g ⊗≫ 𝟙 _ := by
      dsimp only [leftIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, leftZigzag]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [rightIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, rightZigzag]
      bicategory

/-- The two actions commute, so their inverses also agree on the unit. -/
theorem unit_leftIso_inv :
    η ≫ (leftIso η ε).inv ▷ g = η ≫ f ◁ (rightIso η ε).inv := by
  apply (cancel_mono (f ◁ (rightIso η ε).hom)).mp
  rw [Category.assoc, ← whisker_exchange, ← Category.assoc, ← unit_leftIso_hom]
  simp

omit [IsIso (rightZigzag η ε)] in
/-- The first triangle identity uses only invertibility of the first composite. -/
theorem left_triangle :
    leftZigzag η (correctedCounit η ε) = (λ_ f).hom ≫ (ρ_ f).inv := by
  calc
    _ = (η ▷ f ≫ (f ≫ g) ◁ (leftIso η ε).inv) ⊗≫ f ◁ ε := by
      dsimp only [correctedCounit, leftZigzag]
      bicategory
    _ = (λ_ f).hom ≫ ((leftIso η ε).inv ≫ (leftIso η ε).hom) ≫ (ρ_ f).inv := by
      rw [← whisker_exchange]
      change _ = (λ_ f).hom ≫ ((leftIso η ε).inv ≫
        (λ_ f).inv ≫ leftZigzag η ε ≫ (ρ_ f).hom) ≫ (ρ_ f).inv
      dsimp only [leftZigzag]
      bicategory
    _ = _ := by simp

/-- Move the correction across the unit, then past the original counit. -/
theorem right_triangle :
    rightZigzag η (correctedCounit η ε) = (ρ_ g).hom ≫ (λ_ g).inv := by
  calc
    _ = g ◁ (η ≫ (leftIso η ε).inv ▷ g) ⊗≫ ε ▷ g := by
      dsimp only [correctedCounit, rightZigzag]
      bicategory
    _ = g ◁ η ⊗≫ ((g ≫ f) ◁ (rightIso η ε).inv ≫ ε ▷ g) := by
      rw [unit_leftIso_inv]
      bicategory
    _ = (ρ_ g).hom ≫ ((rightIso η ε).hom ≫ (rightIso η ε).inv) ≫ (λ_ g).inv := by
      rw [whisker_exchange]
      change _ = (ρ_ g).hom ≫ (((ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom) ≫
        (rightIso η ε).inv) ≫ (λ_ g).inv
      dsimp only [rightZigzag]
      bicategory
    _ = _ := by simp

/-- An adjunction with the original unit and the corrected counit. -/
def adjunction : Bicategory.Adjunction f g where
  unit := η
  counit := correctedCounit η ε
  left_triangle := left_triangle η ε
  right_triangle := right_triangle η ε

theorem adjunction_unit : (adjunction η ε).unit = η := rfl

theorem adjunction_counit :
    (adjunction η ε).counit = g ◁ (leftIso η ε).inv ≫ ε := rfl

/-- With the unit fixed, it suffices to have some candidate counit
for which both triangle composites are invertible. -/
theorem exists_adjunction_with_unit_iff (η : 𝟙 A ⟶ f ≫ g) :
    (∃ a : Bicategory.Adjunction f g, a.unit = η) ↔
      ∃ ε : g ≫ f ⟶ 𝟙 B, IsIso (leftZigzag η ε) ∧ IsIso (rightZigzag η ε) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.counit, by rw [a.left_triangle]; infer_instance,
      by rw [a.right_triangle]; infer_instance⟩
  · rintro ⟨ε, h₁, h₂⟩
    exact ⟨adjunction η ε, rfl⟩

/-- Elements, Lemma 2.1.11. The two 1-cells form an adjoint pair if and
only if some unit and counit have invertible triangle composites. -/
theorem nonempty_adjunction_iff (f : A ⟶ B) (g : B ⟶ A) :
    Nonempty (Bicategory.Adjunction f g) ↔
      ∃ (η : 𝟙 A ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 B),
        IsIso (leftZigzag η ε) ∧ IsIso (rightZigzag η ε) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.unit, (exists_adjunction_with_unit_iff a.unit).mp ⟨a, rfl⟩⟩
  · rintro ⟨η, ε, h₁, h₂⟩
    exact ⟨adjunction η ε⟩

end

end LeanFormalizations.InfinityCosmos.MinimalAdjunction
