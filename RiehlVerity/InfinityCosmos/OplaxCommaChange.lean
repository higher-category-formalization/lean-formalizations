module

public import RiehlVerity.InfinityCosmos.CommaLegIso
public import RiehlVerity.InfinityCosmos.OplaxCommaMap

/-!
# Changing the outer maps of an oplax comma map

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Observation 3.4.8, p. 80](https://math.jhu.edu/~eriehl/elements.pdf#page=94),
[Proposition 3.4.6(ii)–(iii), pp. 78–79](https://math.jhu.edu/~eriehl/elements.pdf#page=92)
and [Exercise 3.4.iii, p. 82](https://math.jhu.edu/~eriehl/elements.pdf#page=96).
Compatible isomorphisms of the outer maps of an oplax map of cospans give an
isomorphism of any two induced comma maps with the prescribed projection components.
This comparison applies to the outer-map changes used in Exercise 3.4.iii.

The proof uses Mathlib's
[composition law for left whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L74-L80),
[left whiskering of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L225-L229)
and [naturality of the associator](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L347-L354)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).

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

private theorem oplaxCospanPastedCell_change {L : Type*} [Bicategory L]
    {X A B C A' B' C' : L} {f : B ⟶ A} {g : C ⟶ A} {f' : B' ⟶ A'} {g' : C' ⟶ A'}
    {p : A ⟶ A'} {q q' : B ⟶ B'} {r r' : C ⟶ C'}
    (b : X ⟶ B) (c : X ⟶ C) (δ : b ≫ f ⟶ c ≫ g)
    {β : q ≫ f' ⟶ f ≫ p} {β' : q' ≫ f' ⟶ f ≫ p}
    {γ : g ≫ p ⟶ r ≫ g'} {γ' : g ≫ p ⟶ r' ≫ g'}
    (i : q ⟶ q') (j : r ⟶ r')
    (hβ : (i ▷ f') ≫ β' = β) (hγ : γ ≫ (j ▷ g') = γ') :
    oplaxCospanPastedCell b c p q r β δ γ ≫ ((c ◁ j) ▷ g') =
      ((b ◁ i) ▷ f') ≫ oplaxCospanPastedCell b c p q' r' β' δ γ' := by
  rw [← hβ, ← hγ]
  simp only [oplaxCospanPastedCell, Bicategory.whiskerLeft_comp, Category.assoc,
    Bicategory.associator_naturality_middle_assoc, Bicategory.associator_inv_naturality_middle]

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C A' B' C' : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (f' : B' ⟶ A') (g' : C' ⟶ A')
variable (p : A ⟶ A') {q q' : B ⟶ B'} {r r' : C ⟶ C'}
variable {β : ofHom q ≫ ofHom f' ⟶ ofHom f ≫ ofHom p}
variable {β' : ofHom q' ≫ ofHom f' ⟶ ofHom f ≫ ofHom p}
variable {γ : ofHom g ≫ ofHom p ⟶ ofHom r ≫ ofHom g'}
variable {γ' : ofHom g ≫ ofHom p ⟶ ofHom r' ≫ ofHom g'}
variable (u : ofHom q ≅ ofHom q') (v : ofHom r ≅ ofHom r')

local notation "p₀" => ofHom (commaP0 K f g)
local notation "p₁" => ofHom (commaP1 K f g)

/-- Any realizations of the two pastings are isomorphic over the whiskered outer
isomorphisms, with both projections transported along the given leg equalities. -/
theorem oplaxCommaMap_change_of_pastedCell
    (hβ : (u.hom ▷ ofHom f') ≫ β' = β) (hγ : γ ≫ (v.hom ▷ ofHom g') = γ')
    (a : CommaMap K f' g' (p₀ ≫ ofHom q) (p₁ ≫ ofHom r))
    (a' : CommaMap K f' g' (p₀ ≫ ofHom q') (p₁ ≫ ofHom r'))
    (ha : commaPastedCell K f' g' _ _ a = oplaxCommaCell K f g f' g' p q r β γ)
    (ha' : commaPastedCell K f' g' _ _ a' = oplaxCommaCell K f g f' g' p q' r' β' γ') :
    CommaIsoOver K f' g' a a' (p₀ ◁ᵢ u) (p₁ ◁ᵢ v) := by
  apply (commaIsoOver_iff K f' g' a a' (p₀ ◁ᵢ u) (p₁ ◁ᵢ v)).2
  rw [ha, ha']
  exact oplaxCospanPastedCell_change p₀ p₁ (commaCell K f g) u.hom v.hom hβ hγ

/-- The chosen maps of comma objects are isomorphic over the whiskered outer isomorphisms. -/
theorem oplaxCommaMap_change
    (hβ : (u.hom ▷ ofHom f') ≫ β' = β) (hγ : γ ≫ (v.hom ▷ ofHom g') = γ') :
    CommaIsoOver K f' g' (oplaxCommaMap K f g f' g' p q r β γ)
      (oplaxCommaMap K f g f' g' p q' r' β' γ') (p₀ ◁ᵢ u) (p₁ ◁ᵢ v) :=
  oplaxCommaMap_change_of_pastedCell K f g f' g' p u v hβ hγ _ _
    (oplaxCommaMap_pastedCell K f g f' g' p q r β γ)
    (oplaxCommaMap_pastedCell K f g f' g' p q' r' β' γ')

end LeanFormalizations.InfinityCosmos
