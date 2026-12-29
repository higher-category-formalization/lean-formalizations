module

public import LeanFormalizations.InfinityCosmos.GenericArrowComparison

/-!
# Factorization of arrow pasting

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.2.10, pp. 71–72](https://math.jhu.edu/~eriehl/elements.pdf#page=86)
and [Exercise 3.2.ii](https://math.jhu.edu/~eriehl/elements.pdf#page=87).
Pasting with a whiskered 2-cell in a strict bicategory is the composite of
postcomposition by the whiskering 1-cell and pasting with the original 2-cell.
Equality in the arrow category allows the endpoint transports that arise in 1-cell
induction. For the chosen interval cotensor of an ∞-cosmos, the factorization uses
`SimplicialCotensor.genericArrowPasting`.

The proof uses Mathlib's
[whiskering laws and exchange](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L75-L116),
[reverse left-whiskering composition formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L367-L369)
and [postcomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L480)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno). The
[strict associator formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L55)
is by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno).
The [arrow object and square projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L79),
[arrow equality and endpoint transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L128-L143)
and [square constructor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L162-L169)
are by Markus Himmel (copyright (c) 2020 Markus Himmel).
The [transport isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L215)
and [functor equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L248-L262)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
The [strictness instance for the Cat-enriched ordinary construction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L333-L335)
is by Mario Carneiro and Emily Riehl (copyright (c) 2025 Mario Carneiro).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory SimplicialCategory SSet
open scoped Bicategory Simplicial

universe w v u

namespace LeanFormalizations.InfinityCosmos

section Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {E D A : B}
variable {e₀ e₁ e₀' e₁' : E ⟶ A} {d₀ d₁ : D ⟶ A}

/-- Pasting with a 2-cell left-whiskers on objects and right-whiskers with its endpoints on
morphisms. -/
def arrowPasting (X : B) (ε : e₀ ⟶ e₁) : (X ⟶ E) ⥤ Arrow (X ⟶ A) where
  obj f := Arrow.mk (f ◁ ε)
  map τ := Arrow.homMk (τ ▷ e₀) (τ ▷ e₁) (Bicategory.whisker_exchange τ ε).symm
  map_id f := Arrow.hom_ext _ _ (Bicategory.id_whiskerRight f e₀) (Bicategory.id_whiskerRight f e₁)
  map_comp τ σ := Arrow.hom_ext _ _
    (Bicategory.comp_whiskerRight τ σ e₀) (Bicategory.comp_whiskerRight τ σ e₁)

/-- The arrow assigned to a 1-cell is its left whiskering of the given 2-cell. -/
theorem arrowPasting_obj (X : B) (ε : e₀ ⟶ e₁) (f : X ⟶ E) :
    (arrowPasting X ε).obj f = Arrow.mk (f ◁ ε) := rfl

/-- The left side of a pasted square is right whiskering with the source endpoint. -/
theorem arrowPasting_map_left (X : B) (ε : e₀ ⟶ e₁) {f g : X ⟶ E} (τ : f ⟶ g) :
    ((arrowPasting X ε).map τ).left = τ ▷ e₀ := rfl

/-- The right side of a pasted square is right whiskering with the target endpoint. -/
theorem arrowPasting_map_right (X : B) (ε : e₀ ⟶ e₁) {f g : X ⟶ E} (τ : f ⟶ g) :
    ((arrowPasting X ε).map τ).right = τ ▷ e₁ := rfl

/-- Equality of 2-cells in the arrow category identifies the endpoints and the pasting functors. -/
theorem arrowPasting_congr (X : B) {ε : e₀ ⟶ e₁} {ε' : e₀' ⟶ e₁'}
    (H : Arrow.mk ε = Arrow.mk ε') : arrowPasting X ε = arrowPasting X ε' := by
  obtain ⟨h₀, h₁, hε⟩ := (Arrow.mk_eq_mk_iff _ _).mp H
  subst e₀' e₁'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hε
  rw [hε]

variable [Bicategory.Strict B]

/-- Pasting with a left-whiskered 2-cell is postcomposition followed by pasting. -/
theorem arrowPasting_whiskerLeft (X : B) (h : E ⟶ D) (δ : d₀ ⟶ d₁) :
    arrowPasting X (h ◁ δ) = Bicategory.postcomp X h ⋙ arrowPasting X δ := by
  have hObj (f : X ⟶ E) :
      (arrowPasting X (h ◁ δ)).obj f = (Bicategory.postcomp X h ⋙ arrowPasting X δ).obj f := by
    refine (Arrow.mk_eq_mk_iff _ _).mpr
      ⟨(Bicategory.Strict.assoc f h d₀).symm, (Bicategory.Strict.assoc f h d₁).symm, ?_⟩
    change f ◁ h ◁ δ = eqToHom (Bicategory.Strict.assoc f h d₀).symm ≫
      ((f ≫ h) ◁ δ) ≫ eqToHom (Bicategory.Strict.assoc f h d₁)
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] using
      Bicategory.comp_whiskerLeft_symm f h δ
  -- The object equality transports each side of the square along the strict associativity law.
  refine CategoryTheory.Functor.ext hObj ?_
  intro f g τ
  apply Arrow.hom_ext
  · simp only [Arrow.comp_left, Arrow.eqToHom_left]
    change τ ▷ (h ≫ d₀) = eqToHom (Bicategory.Strict.assoc f h d₀).symm ≫
      (τ ▷ h ▷ d₀) ≫ eqToHom (Bicategory.Strict.assoc g h d₀)
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] using
      Bicategory.whiskerRight_comp τ h d₀
  · simp only [Arrow.comp_right, Arrow.eqToHom_right]
    change τ ▷ (h ≫ d₁) = eqToHom (Bicategory.Strict.assoc f h d₁).symm ≫
      (τ ▷ h ▷ d₁) ≫ eqToHom (Bicategory.Strict.assoc g h d₁)
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] using
      Bicategory.whiskerRight_comp τ h d₁

/-- The strict factorization also holds with endpoints identified by equality in the arrow category. -/
theorem arrowPasting_factorization (X : B) (h : E ⟶ D) (δ : d₀ ⟶ d₁) {ε : e₀ ⟶ e₁}
    (H : Arrow.mk ε = Arrow.mk (h ◁ δ)) :
    arrowPasting X ε = Bicategory.postcomp X h ⋙ arrowPasting X δ :=
  (arrowPasting_congr X H).trans (arrowPasting_whiskerLeft X h δ)

end Bicategory

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Pasting with the generic arrow is the existing native comparison functor. -/
theorem arrowPasting_genericArrow {A : C} (T : SimplicialCotensor (Δ[1] : SSet.{v}) A) (X : C) :
    arrowPasting (of X) T.genericArrow = T.genericArrowPasting X := rfl

/-- In the homotopy 2-category of an ∞-cosmos, pasting with a 2-cell represented by `h`
factors through the actual generic arrow comparison of the chosen interval cotensor. -/
theorem genericArrowPasting_factorization (K : InfinityCosmos C) (X A : C) {E : C}
    (h : of E ⟶ of (K.cotensor Δ[1] A).obj) {e₀ e₁ : of E ⟶ of A} {ε : e₀ ⟶ e₁}
    (H : Arrow.mk ε = Arrow.mk (h ◁ (K.cotensor Δ[1] A).genericArrow)) :
    arrowPasting (of X) ε = Bicategory.postcomp (of X) h ⋙ (K.cotensor Δ[1] A).genericArrowPasting X :=
  (arrowPasting_factorization (of X) h _ H).trans
    (congrArg (Bicategory.postcomp (of X) h ⋙ ·) (arrowPasting_genericArrow _ X))

end LeanFormalizations.InfinityCosmos
