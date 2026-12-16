module

public import LeanFormalizations.InfinityCosmos.CommaClassification
public import LeanFormalizations.InfinityCosmos.RightKanCounitComparison

/-!
# Identity insertion for the native right Kan counit comparison

[Phase III DTT IV §5](https://github.com/higher-category-formalization/directed-type-theory/blob/d63a8dfb6a436b5d542b22ddfd3334722b48b9c6/okf/phase3/08-synthesis/applications.md#5-local-limits-and-the-designated-right-extension)
uses the insertion `j(a) = (u a, a, 1_{u a})` into `B ↓ u`. Here the native comma
classification gives a chosen representative of the identity cell, and restriction of the
competitor cone along this representative uses the supplied counit.

The choice uses Mathlib's
[quotient representatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Quot.lean#L359-L380)
by Johannes Hölzl (copyright (c) 2017 Johannes Hölzl) and the
[inverse law for an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L247)
by Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation).
The calculation uses
[whiskering, associators and unitors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61-L112)
and the
[strict associator and equality whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2021 and 2022 Yuma Mizuno), as well as
[equality morphisms and their cancellation laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L98)
and [their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L215)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Bicategory SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
  {A B C : D} (u : A ⟶ B)

/-- Choose a map into `B ↓ u` whose projections are `u` and `𝟙 A` and whose pasted cell
is the identity of `u`, with unitors at its endpoints. -/
noncomputable def nativeIdentityInsertion : CommaMap K (𝟙 B) u (ofHom u) (𝟙 (of A)) :=
  ((commaClassification K (𝟙 B) u (ofHom u) (𝟙 (of A))).symm
    ((ρ_ (ofHom u)).hom ≫ (λ_ (ofHom u)).inv)).out

local notation "j" => nativeIdentityInsertion K u
local notation "p₀" => ofHom (commaP0 K (𝟙 B) u)
local notation "p₁" => ofHom (commaP1 K (𝟙 B) u)

/-- Pasting at the fixed projections of the chosen insertion gives the unit cell. -/
@[simp] theorem nativeIdentityInsertion_pasted :
    commaPastedCell K (𝟙 B) u (ofHom u) (𝟙 (of A)) j =
      (ρ_ (ofHom u)).hom ≫ (λ_ (ofHom u)).inv := by
  rw [← commaClassification_mk, nativeIdentityInsertion, Quotient.out_eq, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The whiskered native comma cell is the unit cell at the two chosen projection transports. -/
theorem whisker_nativeIdentityInsertion :
    (j).hom ◁ commaCell K (𝟙 B) u =
      (α_ (j).hom p₀ (𝟙 (of B))).inv ≫ (eqToIso (j).fac₀).hom ▷ 𝟙 (of B) ≫
        (ρ_ (ofHom u)).hom ≫ (λ_ (ofHom u)).inv ≫ (eqToIso (j).fac₁).inv ▷ ofHom u ≫
        (α_ (j).hom p₁ (ofHom u)).hom := by
  have pasted := nativeIdentityInsertion_pasted K u
  rw [commaPastedCell] at pasted
  erw [eqToHom_comp_iff, comp_eqToHom_iff] at pasted
  erw [Category.assoc, Category.assoc] at pasted
  simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans_assoc, eqToHom_trans] using pasted

/-- At the chosen identity insertion, the native comma cone of `z` restricts to `u ◁ z`
followed by the supplied counit, with the projection transports and unitors displayed. -/
theorem whiskerLeft_commaCone_at_nativeIdentityInsertion
    (R : of B ⟶ of C) (F : of A ⟶ of C) (ε : ofHom u ≫ R ⟶ F)
    {h : of B ⟶ of C} (z : h ⟶ 𝟙 (of B) ≫ R) :
    (j).hom ◁ RightKanCounitComparison.commaCone K u (𝟙 B) R F ε z =
      (α_ (j).hom p₀ h).inv ≫ (eqToIso (j).fac₀).hom ▷ h ≫ ofHom u ◁ z ≫
        ofHom u ◁ (λ_ R).hom ≫ ε ≫ (λ_ F).inv ≫ (eqToIso (j).fac₁).inv ▷ F ≫
        (α_ (j).hom p₁ F).hom := by
  have native := RightKanCounitComparison.whiskerLeft_commaCone K u (𝟙 B) R F ε (j).hom z
  have general := RightKanCounitComparison.whiskerLeft_cone (ofHom u) R F ε p₀ p₁
    (commaCell K (𝟙 B) u) (j).hom z
  exact native.trans (general.symm.trans
    (RightKanCounitComparison.whiskerLeft_cone_of_insertion (ofHom u) R F ε p₀ p₁
      (commaCell K (𝟙 B) u) (j).hom (eqToIso (j).fac₀) (eqToIso (j).fac₁)
      (whisker_nativeIdentityInsertion K u) z))

end LeanFormalizations.InfinityCosmos
