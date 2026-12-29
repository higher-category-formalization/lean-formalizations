module

public import RiehlVerity.InfinityCosmos.CommaClassification

/-!
# Oplax maps between comma ∞-categories

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Observation 3.4.8, p. 80](https://math.jhu.edu/~eriehl/elements.pdf#page=94).
An oplax map of cospans induces a map of their comma objects. Pasting with the target
comma cone gives the source cone pasted with the two cells of the oplax map. The comma
classification identifies all such realizations up to isomorphism over the fixed legs.

The pasting uses Mathlib's
[whiskering and associator](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61-L69)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno). The construction uses
[quotient representatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Quot.lean#L359-L380)
by Johannes Hölzl (copyright (c) 2017 Johannes Hölzl) and the
[inverse law for an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L247)
by Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation).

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

/-- Paste a cone with an oplax map of cospans, using the legs `b ≫ q` and `c ≫ r`. -/
@[expose] def oplaxCospanPastedCell {L : Type*} [Bicategory L]
    {X A B C A' B' C' : L} {f : B ⟶ A} {g : C ⟶ A} {f' : B' ⟶ A'} {g' : C' ⟶ A'}
    (b : X ⟶ B) (c : X ⟶ C) (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C')
    (β : q ≫ f' ⟶ f ≫ p) (α : b ≫ f ⟶ c ≫ g) (γ : g ≫ p ⟶ r ≫ g') :
    (b ≫ q) ≫ f' ⟶ (c ≫ r) ≫ g' :=
  (α_ b q f').hom ≫ (b ◁ β) ≫ (α_ b f p).inv ≫ (α ▷ p) ≫
    (α_ c g p).hom ≫ (c ◁ γ) ≫ (α_ c r g').inv

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C A' B' C' : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (f' : B' ⟶ A') (g' : C' ⟶ A')
variable (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C')
variable (β : ofHom q ≫ ofHom f' ⟶ ofHom f ≫ ofHom p)
variable (γ : ofHom g ≫ ofHom p ⟶ ofHom r ≫ ofHom g')

local notation "p₀" => ofHom (commaP0 K f g)
local notation "p₁" => ofHom (commaP1 K f g)
local notation "leftLeg" => (p₀ ≫ ofHom q)
local notation "rightLeg" => (p₁ ≫ ofHom r)

/-- The source comma cell pasted with the two cells of the oplax map of cospans. -/
@[expose] noncomputable def oplaxCommaCell : leftLeg ≫ ofHom f' ⟶ rightLeg ≫ ofHom g' :=
  oplaxCospanPastedCell p₀ p₁ (ofHom p) (ofHom q) (ofHom r) β (commaCell K f g) γ

/-- A chosen induced map of comma objects, with both projections recorded in `CommaMap`. -/
noncomputable def oplaxCommaMap : CommaMap K f' g' leftLeg rightLeg :=
  ((commaClassification K f' g' leftLeg rightLeg).symm
    (oplaxCommaCell K f g f' g' p q r β γ)).out

/-- The induced map pastes with the actual target comma cone to give the displayed cell,
after transport along its two projection equalities. -/
@[simp] theorem oplaxCommaMap_pastedCell :
    commaPastedCell K f' g' leftLeg rightLeg (oplaxCommaMap K f g f' g' p q r β γ) =
      oplaxCommaCell K f g f' g' p q r β γ := by
  rw [← commaClassification_mk, oplaxCommaMap, Quotient.out_eq, Equiv.apply_symm_apply]

/-- A map with the specified projections realizes the same pasted cell exactly when it is
isomorphic to the chosen map over both fixed legs. -/
theorem commaFiberedIso_oplaxCommaMap_iff (a : CommaMap K f' g' leftLeg rightLeg) :
    CommaFiberedIso K f' g' leftLeg rightLeg a (oplaxCommaMap K f g f' g' p q r β γ) ↔
      commaPastedCell K f' g' leftLeg rightLeg a = oplaxCommaCell K f g f' g' p q r β γ := by
  rw [commaFiberedIso_iff_commaPastedCell_eq, oplaxCommaMap_pastedCell]

end LeanFormalizations.InfinityCosmos
