module

public import RiehlVerity.InfinityCosmos.CommaWeakUniversalProperty
public import RiehlVerity.InfinityCosmos.FiberedEquivalence

import RiehlVerity.InfinityCosmos.ArrowPastingFactorization

/-!
# Fibered uniqueness of comma objects

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
the converse of Proposition 3.4.11 and footnote 4, p. 81](https://math.jhu.edu/~eriehl/elements.pdf#page=95).
The three clauses of Proposition 3.4.6 give two comparison maps with fixed legs and
an invertible 2-cell from each identity to the corresponding composite. Proposition
3.6.4(ii), in the form `Slice.reflectsEquivalence`, gives an equivalence in the
homotopy 2-category of the enriched slice over the ordered base product.

The proof uses Mathlib's
[arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L102)
and [equality of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L143)
by Markus Himmel (copyright (c) 2020 Markus Himmel).
The [identity whiskering formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L81-L84)
and [postcomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L480)
are by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).
The [strict bicategory equations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L55)
and [whiskering of equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L74-L78)
are by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno).
The [equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
The [conversion of an invertible morphism to an isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L276-L279)
is by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
The [binary product lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L82-L89)
and its [composition law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L135-L140)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

variable {M : Type u} [Category.{v} M] [SimplicialCategory M]
  {A B C D E : M} {f : B ⟶ A} {g : C ⟶ A}
  {d₀ : D ⟶ B} {d₁ : D ⟶ C} {e₀ : E ⟶ B} {e₁ : E ⟶ C}

local notation "F" => ofHom f
local notation "G" => ofHom g
local notation "p₀" => ofHom d₀
local notation "p₁" => ofHom d₁

/-- The three weak comma clauses of Proposition 3.4.6 for a 2-cell over a cospan. -/
structure IsWeakCommaCone (δ : ofHom (d₀ ≫ f) ⟶ ofHom (d₁ ≫ g)) : Prop where
  /-- A 2-cell between the composites with `f` and `g` is induced over the given legs. -/
  oneCellInduction {X : M} (b : of X ⟶ of B) (c : of X ⟶ of C)
    (α : b ≫ F ⟶ c ≫ G) :
    ∃ a : of X ⟶ of D, a ≫ p₀ = b ∧ a ≫ p₁ = c ∧ Arrow.mk (a ◁ δ) = Arrow.mk α
  /-- Compatible 2-cells on the two legs lift to a 2-cell into the apex. -/
  twoCellInduction {X : M} {a a' : of X ⟶ of D}
    (τ₀ : a ≫ p₀ ⟶ a' ≫ p₀) (τ₁ : a ≫ p₁ ⟶ a' ≫ p₁)
    (w : (a ◁ δ) ≫ ((α_ a p₁ G).inv ≫ (τ₁ ▷ G) ≫ (α_ a' p₁ G).hom) =
      ((α_ a p₀ F).inv ≫ (τ₀ ▷ F) ≫ (α_ a' p₀ F).hom) ≫ (a' ◁ δ)) :
    ∃ τ : a ⟶ a', τ ▷ p₀ = τ₀ ∧ τ ▷ p₁ = τ₁
  /-- A 2-cell with invertible projections on both legs is invertible. -/
  twoCellConservativity {X : M} {a a' : of X ⟶ of D} (τ : a ⟶ a')
    (h₀ : IsIso (τ ▷ p₀)) (h₁ : IsIso (τ ▷ p₁)) : IsIso τ

/-- The chosen comma cone satisfies the three weak comma clauses. -/
theorem commaCell_isWeakCommaCone (K : InfinityCosmos M) (f : B ⟶ A) (g : C ⟶ A) :
    IsWeakCommaCone (commaCell K f g) where
  oneCellInduction := comma_oneCellInduction K f g
  twoCellInduction := comma_twoCellInduction K f g
  twoCellConservativity := comma_twoCellConservativity K f g

private theorem leg_transport {X Y U V : M} {a a' : of X ⟶ of Y}
    (p : of Y ⟶ of U) (k : of U ⟶ of V)
    (h : a ≫ p = a' ≫ p) (e : a ≫ p ≫ k = a' ≫ p ≫ k) :
    (α_ a p k).inv ≫ (eqToHom h ▷ k) ≫ (α_ a' p k).hom = eqToHom e := by
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans]

private theorem square_of_arrow_mk_eq {H : Type*} [Category H] {U V U' V' : H}
    {α : U ⟶ V} {α' : U' ⟶ V'} (h : Arrow.mk α = Arrow.mk α')
    (h₀ : U = U') (h₁ : V = V') : α ≫ eqToHom h₁ = eqToHom h₀ ≫ α' := by
  subst U' V'
  simpa only [Arrow.mk_inj, eqToHom_refl, Category.comp_id, Category.id_comp] using h

private theorem nonempty_iso_of_commaPasting {X : M} {a a' : of X ⟶ of D}
    {δ : ofHom (d₀ ≫ f) ⟶ ofHom (d₁ ≫ g)} (hδ : IsWeakCommaCone δ)
    (h₀ : a ≫ p₀ = a' ≫ p₀) (h₁ : a ≫ p₁ = a' ≫ p₁)
    (h : Arrow.mk (a ◁ δ) = Arrow.mk (a' ◁ δ)) : Nonempty (a ≅ a') := by
  -- Transport identities along the equalities of the legs before whiskering with f and g.
  obtain ⟨τ, hτ₀, hτ₁⟩ := hδ.twoCellInduction (eqToHom h₀) (eqToHom h₁) (by
    erw [leg_transport p₀ F h₀ (congrArg Arrow.left h),
      leg_transport p₁ G h₁ (congrArg Arrow.right h)]
    exact square_of_arrow_mk_eq h (congrArg Arrow.left h) (congrArg Arrow.right h))
  have : IsIso τ := hδ.twoCellConservativity τ
    (by rw [hτ₀]; infer_instance) (by rw [hτ₁]; infer_instance)
  exact ⟨asIso τ⟩

private theorem nonempty_iso_id_of_commaComparisons
    {δ : ofHom (d₀ ≫ f) ⟶ ofHom (d₁ ≫ g)} {ε : ofHom (e₀ ≫ f) ⟶ ofHom (e₁ ≫ g)}
    (hδ : IsWeakCommaCone δ) {s : of D ⟶ of E} {t : of E ⟶ of D}
    (hs₀ : s ≫ ofHom e₀ = p₀) (hs₁ : s ≫ ofHom e₁ = p₁)
    (ht₀ : t ≫ p₀ = ofHom e₀) (ht₁ : t ≫ p₁ = ofHom e₁)
    (hs : Arrow.mk (s ◁ ε) = Arrow.mk δ) (ht : Arrow.mk (t ◁ δ) = Arrow.mk ε) :
    Nonempty (𝟙 (of D) ≅ s ≫ t) := by
  have hComp : Arrow.mk ((s ≫ t) ◁ δ) = Arrow.mk δ := by
    have h := congrArg (fun P => P.obj s) (arrowPasting_factorization (of D) t δ ht.symm)
    exact h.symm.trans hs
  have hId : Arrow.mk (𝟙 (of D) ◁ δ) = Arrow.mk δ := by
    refine (Arrow.mk_eq_mk_iff _ _).mpr
      ⟨Bicategory.Strict.id_comp _, Bicategory.Strict.id_comp _, ?_⟩
    simpa only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv] using
      Bicategory.id_whiskerLeft δ
  apply nonempty_iso_of_commaPasting hδ _ _ (hId.trans hComp.symm)
  · rw [Bicategory.Strict.id_comp, Bicategory.Strict.assoc, ht₀, hs₀]
  · rw [Bicategory.Strict.id_comp, Bicategory.Strict.assoc, ht₁, hs₁]

/-- Isofibrations over the ordered product whose comma cells satisfy the three weak comma clauses
are equivalent in the homotopy 2-category of the enriched slice. -/
theorem commaFiberedUniqueness (K : InfinityCosmos M) [HasBinaryProduct C B]
    (hd : K.isofibrations (prod.lift d₁ d₀)) (he : K.isofibrations (prod.lift e₁ e₀))
    (δ : ofHom (d₀ ≫ f) ⟶ ofHom (d₁ ≫ g)) (ε : ofHom (e₀ ≫ f) ⟶ ofHom (e₁ ≫ g))
    (hδ : IsWeakCommaCone δ) (hε : IsWeakCommaCone ε) :
    Nonempty (Bicategory.Equivalence (of (Slice.mk (prod.lift d₁ d₀) hd))
      (of (Slice.mk (prod.lift e₁ e₀) he))) := by
  obtain ⟨s, hs₀, hs₁, hs⟩ := hε.oneCellInduction p₀ p₁ δ
  obtain ⟨t, ht₀, ht₁, ht⟩ := hδ.oneCellInduction (ofHom e₀) (ofHom e₁) ε
  have hsOver := (prod.comp_lift (C := M) s e₁ e₀).trans
    (congrArg₂ (prod.lift (C := M)) hs₁ hs₀)
  let sSlice : Slice.mk (prod.lift d₁ d₀) hd ⟶ Slice.mk (prod.lift e₁ e₀) he :=
    Slice.homMk s hsOver
  obtain ⟨η⟩ := nonempty_iso_id_of_commaComparisons hδ hs₀ hs₁ ht₀ ht₁ hs ht
  obtain ⟨θ⟩ := nonempty_iso_id_of_commaComparisons hε ht₀ ht₁ hs₀ hs₁ ht hs
  obtain ⟨_, equiv, _⟩ := Slice.reflectsEquivalence sSlice η θ.symm
  exact ⟨equiv⟩

/-- An isofibration satisfying the weak comma clauses is fibered equivalent to the
chosen comma projection. -/
theorem commaFiberedUniqueness_comma (K : InfinityCosmos M) :
    let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
    ∀ (hd : K.isofibrations (prod.lift d₁ d₀))
      (δ : ofHom (d₀ ≫ f) ⟶ ofHom (d₁ ≫ g)), IsWeakCommaCone δ →
      Nonempty (Bicategory.Equivalence (of (Slice.mk (prod.lift d₁ d₀) hd))
        (of (Slice.mk (commaProjection K f g) (isofibration_commaProjection K f g)))) := by
  let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
  dsimp only
  intro hd δ hδ
  have he : K.isofibrations (prod.lift (commaP1 K f g) (commaP0 K f g)) :=
    (commaProjection_eq_prod_lift K f g) ▸ (isofibration_commaProjection K f g)
  have h := commaFiberedUniqueness K hd he δ (commaCell K f g) hδ (commaCell_isWeakCommaCone K f g)
  -- Identify the ordered lift with the actual chosen comma projection.
  generalize hp : prod.lift (commaP1 K f g) (commaP0 K f g) = p at he h
  cases (commaProjection_eq_prod_lift K f g).trans hp
  exact h

end LeanFormalizations.InfinityCosmos
