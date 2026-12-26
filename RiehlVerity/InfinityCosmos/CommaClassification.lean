module

public import RiehlVerity.InfinityCosmos.CommaWeakUniversalProperty

/-!
# Classification by the comma cone

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.4.7, p. 79](https://math.jhu.edu/~eriehl/elements.pdf#page=93).
For fixed legs, pasting with the comma cone bijects fibered isomorphism classes of maps into
the comma object with 2-cells between the two composites in the homotopy 2-category.

The proof uses Mathlib's
[arrow objects and injectivity at fixed endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L102)
and [transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160)
by Markus Himmel (copyright (c) 2020 Markus Himmel).
The [whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L101-L116),
[strict associator formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L45-L55)
and [whiskering of equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L74-L78)
are by Yuma Mizuno (copyright (c) 2021 and 2022 Yuma Mizuno).
The [equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
The [conversion of an invertible morphism to an isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L276-L279)
is by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
The [equivalence induced by a bijection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L817-L825)
is by Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C X : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A)
variable (b : of X ⟶ of B) (c : of X ⟶ of C)

local notation "p₀" => ofHom (commaP0 K f g)
local notation "p₁" => ofHom (commaP1 K f g)
local notation "φ" => commaCell K f g

/-- A map into the comma object with specified projections `b` and `c`. -/
structure CommaMap where
  /-- The underlying map into the comma object. -/
  hom : of X ⟶ of (comma K f g)
  /-- The projection to the domain of `f`. -/
  fac₀ : hom ≫ p₀ = b
  /-- The projection to the domain of `g`. -/
  fac₁ : hom ≫ p₁ = c

/-- The whiskered comma cell, transported to the fixed composites. -/
@[expose] noncomputable def commaPastedCell (a : CommaMap K f g b c) :
    b ≫ ofHom f ⟶ c ≫ ofHom g :=
  eqToHom ((Bicategory.Strict.assoc a.hom p₀ (ofHom f)).symm.trans
    (congrArg (fun k ↦ k ≫ ofHom f) a.fac₀)).symm ≫ (a.hom ◁ φ) ≫
  eqToHom ((Bicategory.Strict.assoc a.hom p₁ (ofHom g)).symm.trans
    (congrArg (fun k ↦ k ≫ ofHom g) a.fac₁))

/-- A fibered isomorphism has transported identities as both projections. -/
@[expose] def CommaFiberedIso (a a' : CommaMap K f g b c) : Prop :=
  ∃ i : a.hom ≅ a'.hom,
    i.hom ▷ p₀ = eqToHom (a.fac₀.trans a'.fac₀.symm) ∧
    i.hom ▷ p₁ = eqToHom (a.fac₁.trans a'.fac₁.symm)

private theorem arrow_mk_commaPastedCell (a : CommaMap K f g b c) :
    Arrow.mk (commaPastedCell K f g b c a) = Arrow.mk (a.hom ◁ φ) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ φ) _

private theorem leg_transport {Y U V : D}
    (a a' : of X ⟶ of Y) (p : of Y ⟶ of U) (k : of U ⟶ of V)
    (h : a ≫ p = a' ≫ p) (e : a ≫ p ≫ k = a' ≫ p ≫ k) :
    (α_ a p k).inv ≫ (eqToHom h ▷ k) ≫ (α_ a' p k).hom = eqToHom e := by
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans]

private theorem arrow_mk_eq_iff_square {E : Type*} [Category E] {U V U' V' : E}
    (α : U ⟶ V) (α' : U' ⟶ V') (h₀ : U = U') (h₁ : V = V') :
    Arrow.mk α = Arrow.mk α' ↔ α ≫ eqToHom h₁ = eqToHom h₀ ≫ α' := by
  subst U' V'
  simp only [Arrow.mk_inj, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Two maps with the specified legs are fibered isomorphic exactly when the pasted 2-cells
at the fixed composites agree. -/
theorem commaFiberedIso_iff_commaPastedCell_eq {a a' : CommaMap K f g b c} :
    CommaFiberedIso K f g b c a a' ↔
      commaPastedCell K f g b c a = commaPastedCell K f g b c a' := by
  rw [← Arrow.mk_inj, arrow_mk_commaPastedCell, arrow_mk_commaPastedCell]
  let h₀ := a.fac₀.trans a'.fac₀.symm
  let h₁ := a.fac₁.trans a'.fac₁.symm
  -- Reassociate each leg before applying the fixed-leg identifications.
  let e₀ : a.hom ≫ p₀ ≫ ofHom f = a'.hom ≫ p₀ ≫ ofHom f :=
    (Bicategory.Strict.assoc a.hom p₀ (ofHom f)).symm.trans
      ((congrArg (· ≫ ofHom f) h₀).trans (Bicategory.Strict.assoc a'.hom p₀ (ofHom f)))
  let e₁ : a.hom ≫ p₁ ≫ ofHom g = a'.hom ≫ p₁ ≫ ofHom g :=
    (Bicategory.Strict.assoc a.hom p₁ (ofHom g)).symm.trans
      ((congrArg (· ≫ ofHom g) h₁).trans (Bicategory.Strict.assoc a'.hom p₁ (ofHom g)))
  refine Iff.trans ?_ (arrow_mk_eq_iff_square (a.hom ◁ φ) (a'.hom ◁ φ) e₀ e₁).symm
  constructor
  · rintro ⟨i, hi₀, hi₁⟩
    have w := Bicategory.whisker_exchange i.hom φ
    erw [Bicategory.whiskerRight_comp i.hom p₁ (ofHom g),
      Bicategory.whiskerRight_comp i.hom p₀ (ofHom f), hi₀, hi₁,
      leg_transport a.hom a'.hom p₀ (ofHom f) h₀ e₀,
      leg_transport a.hom a'.hom p₁ (ofHom g) h₁ e₁] at w
    exact w
  · intro w
    obtain ⟨τ, hτ₀, hτ₁⟩ :=
      comma_twoCellInduction K f g (eqToHom h₀) (eqToHom h₁) (by
        erw [leg_transport a.hom a'.hom p₀ (ofHom f) h₀ e₀,
          leg_transport a.hom a'.hom p₁ (ofHom g) h₁ e₁]
        exact w)
    have : IsIso τ := comma_twoCellConservativity K f g τ
      (by rw [hτ₀]; infer_instance) (by rw [hτ₁]; infer_instance)
    exact ⟨asIso τ, hτ₀, hτ₁⟩

/-- The equivalence relation of fibered isomorphism on maps with fixed comma projections. -/
@[expose] def commaFiberedIsoSetoid : Setoid (CommaMap K f g b c) where
  r := CommaFiberedIso K f g b c
  iseqv := by
    let h {a a' : CommaMap K f g b c} :=
      commaFiberedIso_iff_commaPastedCell_eq K f g b c (a := a) (a' := a')
    exact ⟨fun _ ↦ h.mpr rfl, fun haa' ↦ h.mpr (h.mp haa').symm,
      fun haa' ha'a'' ↦ h.mpr ((h.mp haa').trans (h.mp ha'a''))⟩

/-- Pasting with the comma cone bijects fibered isomorphism classes of maps with fixed
projections with 2-cells between the corresponding composites. -/
noncomputable def commaClassification :
    Quotient (commaFiberedIsoSetoid K f g b c) ≃ (b ≫ ofHom f ⟶ c ≫ ofHom g) := by
  refine Equiv.ofBijective (Quotient.lift (commaPastedCell K f g b c)
    (fun _ _ h ↦ (commaFiberedIso_iff_commaPastedCell_eq K f g b c).mp h)) ⟨?_, ?_⟩
  · intro a a'
    refine Quotient.inductionOn₂ a a' ?_
    intro a a' h
    exact Quotient.sound ((commaFiberedIso_iff_commaPastedCell_eq K f g b c).mpr h)
  · intro α
    obtain ⟨a, ha₀, ha₁, h⟩ := comma_oneCellInduction K f g b c α
    refine ⟨Quotient.mk _ ⟨a, ha₀, ha₁⟩, (Arrow.mk_inj _ _).mp ?_⟩
    exact (arrow_mk_commaPastedCell K f g b c ⟨a, ha₀, ha₁⟩).trans h

/-- On a representative, the classification is the pasted comma cell. -/
@[simp] theorem commaClassification_mk (a : CommaMap K f g b c) :
    commaClassification K f g b c (Quotient.mk (commaFiberedIsoSetoid K f g b c) a) =
      commaPastedCell K f g b c a := by rfl

end LeanFormalizations.InfinityCosmos
