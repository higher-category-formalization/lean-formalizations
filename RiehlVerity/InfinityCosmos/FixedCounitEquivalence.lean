module

public import RiehlVerity.InfinityCosmos.MinimalAdjunction

/-!
# Adjoint equivalences with a prescribed counit

[Riehl–Verity, *Elements*, Exercise 2.1.iii][exercise] asks for the dual of
the correction in Lemma 2.1.11 applied to Proposition 2.1.12. Normalize the
left triangle composite and act on the unit by its inverse. For the
right triangle this acts on the same middle factor as the existing
counit correction, so its proof applies by coherence. Only the final promotion
to an adjoint equivalence needs invertible input cells.

[exercise]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=61

Uses Mathlib's [bicategorical adjunctions and equivalences][adj]
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno),
[whisker exchange][exchange] and the [bicategory tactic][tactic]
by Yuma Mizuno (copyright (c) 2021 and 2024 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).

[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L49-L288
[exchange]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L119
[tactic]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Tactic/CategoryTheory/Bicategory/Basic.lean#L39-L56
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.MinimalAdjunction

noncomputable section

variable {D : Type u} [Bicategory.{w, v} D] {A B : D} {f : A ⟶ B} {g : B ⟶ A}
    (η : 𝟙 A ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 B)

/-- Correct the proposed unit using the inverse normalized triangle on the left adjoint. -/
def correctedUnit [IsIso (leftZigzag η ε)] : 𝟙 A ⟶ f ≫ g :=
  η ≫ (leftIso η ε).inv ▷ g

variable [IsIso (leftZigzag η ε)] [IsIso (rightZigzag η ε)]

omit [IsIso (rightZigzag η ε)] in
theorem correctedUnit_left_triangle :
    leftZigzag (correctedUnit η ε) ε = (λ_ f).hom ≫ (ρ_ f).inv := by
  calc
    _ = η ▷ f ⊗≫ ((leftIso η ε).inv ▷ (g ≫ f) ≫ f ◁ ε) := by
      dsimp only [leftZigzag, correctedUnit]
      bicategory
    _ = (λ_ f).hom ≫ ((leftIso η ε).hom ≫ (leftIso η ε).inv) ≫ (ρ_ f).inv := by
      rw [← whisker_exchange]
      change _ = (λ_ f).hom ≫ (((λ_ f).inv ≫ leftZigzag η ε ≫
        (ρ_ f).hom) ≫ (leftIso η ε).inv) ≫ (ρ_ f).inv
      dsimp only [leftZigzag]
      bicategory
    _ = _ := by simp

theorem correctedUnit_right_triangle :
    rightZigzag (correctedUnit η ε) ε = (ρ_ g).hom ≫ (λ_ g).inv := by
  -- The same correction on the middle f can be grouped with either cell.
  refine Eq.trans ?_ (right_triangle η ε)
  dsimp only [rightZigzag, correctedUnit, correctedCounit]
  bicategory

/-- Dual minimal-data criterion with the counit fixed throughout. -/
theorem exists_adjunction_with_counit_iff (ε : g ≫ f ⟶ 𝟙 B) :
    (∃ a : Bicategory.Adjunction f g, a.counit = ε) ↔
      ∃ η : 𝟙 A ⟶ f ≫ g, IsIso (leftZigzag η ε) ∧ IsIso (rightZigzag η ε) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.unit, by rw [a.left_triangle]; infer_instance,
      by rw [a.right_triangle]; infer_instance⟩
  · rintro ⟨η, h₁, h₂⟩
    exact ⟨⟨correctedUnit η ε, ε, correctedUnit_left_triangle η ε,
      correctedUnit_right_triangle η ε⟩, rfl⟩

/-- Promote an equivalence to an adjoint equivalence by changing only its unit. -/
def adjointEquivalenceWithCounit (η : 𝟙 A ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 B) :
    Bicategory.Equivalence A B where
  hom := f
  inv := g
  unit := η ≪≫ whiskerRightIso (leftIso η.hom ε.hom).symm g
  counit := ε
  left_triangle := Iso.ext (correctedUnit_left_triangle η.hom ε.hom)

theorem adjointEquivalenceWithCounit_counit (η : 𝟙 A ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 B) :
    (adjointEquivalenceWithCounit η ε).counit = ε := rfl

end

end LeanFormalizations.InfinityCosmos.MinimalAdjunction
