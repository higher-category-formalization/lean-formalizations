module

public import RiehlVerity.InfinityCosmos.CommaClassification

/-!
# Isomorphisms over specified comma legs

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.4.6(ii)–(iii), pp. 78–79](https://math.jhu.edu/~eriehl/elements.pdf#page=92),
[Proposition 3.4.7, p. 79](https://math.jhu.edu/~eriehl/elements.pdf#page=93)
and [Exercise 3.4.iii, p. 82](https://math.jhu.edu/~eriehl/elements.pdf#page=96).
An isomorphism between two comma maps with prescribed leg isomorphisms exists exactly
when their pasted cells form a commuting square with those leg isomorphisms.
This consequence of two-cell induction and conservativity supplies a comparison criterion
for Exercise 3.4.iii. Identity leg isomorphisms recover the relation in Proposition 3.4.7.

The proof uses Mathlib's
[whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L101-L116)
and [strict associator formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L45-L55)
by Yuma Mizuno (copyright (c) 2021 and 2022 Yuma Mizuno).
The [equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
[Conversion to isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L276-L279)
and [cancellation of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L423-L433)
are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).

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
variable {b b' : of X ⟶ of B} {c c' : of X ⟶ of C}

local notation "p₀" => ofHom (commaP0 K f g)
local notation "p₁" => ofHom (commaP1 K f g)
local notation "φ" => commaCell K f g

/-- There exists an isomorphism whose projections, after transport along the specified leg
equalities, are the prescribed leg isomorphisms. -/
@[expose] def CommaIsoOver (a : CommaMap K f g b c) (a' : CommaMap K f g b' c')
    (i : b ≅ b') (j : c ≅ c') : Prop :=
  ∃ e : a.hom ≅ a'.hom,
    eqToHom a.fac₀.symm ≫ (e.hom ▷ p₀) ≫ eqToHom a'.fac₀ = i.hom ∧
    eqToHom a.fac₁.symm ≫ (e.hom ▷ p₁) ≫ eqToHom a'.fac₁ = j.hom

private theorem commaPastedCell_at_projections (a : of X ⟶ of (comma K f g)) :
    commaPastedCell K f g (a ≫ p₀) (a ≫ p₁) ⟨a, rfl, rfl⟩ =
      (α_ a p₀ (ofHom f)).hom ≫ (a ◁ φ) ≫ (α_ a p₁ (ofHom g)).inv := by
  simp only [commaPastedCell, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  rfl

private theorem conjugated_square_iff {E : Type*} [Category E] {S T S' T' U V U' V' : E}
    (α : U ⟶ V) (α' : U' ⟶ V') (i : S ⟶ S') (j : T ⟶ T')
    (s : S ≅ U) (t : T ≅ V) (s' : S' ≅ U') (t' : T' ≅ V') :
    (s.hom ≫ α ≫ t.inv) ≫ j = i ≫ s'.hom ≫ α' ≫ t'.inv ↔
      α ≫ (t.inv ≫ j ≫ t'.hom) = (s.inv ≫ i ≫ s'.hom) ≫ α' := by
  rw [← Iso.cancel_iso_hom_right _ _ t', ← Iso.cancel_iso_hom_left s.symm]
  simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The pasted cells commute with the prescribed leg isomorphisms exactly when those
isomorphisms are the transported projections of an isomorphism of the given comma maps. -/
theorem commaIsoOver_iff (a : CommaMap K f g b c) (a' : CommaMap K f g b' c')
    (i : b ≅ b') (j : c ≅ c') :
    CommaIsoOver K f g a a' i j ↔
      commaPastedCell K f g b c a ≫ (j.hom ▷ ofHom g) =
        (i.hom ▷ ofHom f) ≫ commaPastedCell K f g b' c' a' := by
  obtain ⟨a, ha₀, ha₁⟩ := a
  obtain ⟨a', ha₀', ha₁'⟩ := a'
  cases ha₀
  cases ha₁
  cases ha₀'
  cases ha₁'
  simp only [CommaIsoOver, eqToHom_refl, Category.id_comp, Category.comp_id,
    commaPastedCell_at_projections]
  -- Compare the square at the pasted cells with the square at the whiskered comma cone.
  erw [conjugated_square_iff (a ◁ φ) (a' ◁ φ) (i.hom ▷ ofHom f) (j.hom ▷ ofHom g)
    (α_ a p₀ (ofHom f)) (α_ a p₁ (ofHom g)) (α_ a' p₀ (ofHom f)) (α_ a' p₁ (ofHom g))]
  constructor
  · rintro ⟨e, he₀, he₁⟩
    have w := Bicategory.whisker_exchange e.hom φ
    erw [Bicategory.whiskerRight_comp e.hom p₁ (ofHom g),
      Bicategory.whiskerRight_comp e.hom p₀ (ofHom f), he₀, he₁] at w
    exact w
  · intro w
    obtain ⟨τ, hτ₀, hτ₁⟩ := comma_twoCellInduction K f g i.hom j.hom
      w
    have : IsIso τ := comma_twoCellConservativity K f g τ
      (by rw [hτ₀]; infer_instance) (by rw [hτ₁]; infer_instance)
    exact ⟨asIso τ, hτ₀, hτ₁⟩

private theorem transport_eq_id_iff {E : Type*} [Category E] {x y z : E}
    (p : x = z) (q : y = z) (τ : x ⟶ y) :
    eqToHom p.symm ≫ τ ≫ eqToHom q = 𝟙 z ↔ τ = eqToHom (p.trans q.symm) := by
  subst x y
  simp

/-- Identity leg isomorphisms recover the fibered isomorphism relation on fixed legs. -/
theorem commaIsoOver_refl_iff_commaFiberedIso (a a' : CommaMap K f g b c) :
    CommaIsoOver K f g a a' (Iso.refl b) (Iso.refl c) ↔ CommaFiberedIso K f g b c a a' := by
  simp only [CommaIsoOver, CommaFiberedIso, Iso.refl_hom]
  exact exists_congr (fun e ↦ and_congr
    (transport_eq_id_iff a.fac₀ a'.fac₀ (e.hom ▷ p₀))
    (transport_eq_id_iff a.fac₁ a'.fac₁ (e.hom ▷ p₁)))

end LeanFormalizations.InfinityCosmos
