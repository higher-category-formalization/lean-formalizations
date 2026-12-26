module

public import RiehlVerity.InfinityCosmos.OplaxCommaMap
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Functoriality of comma ∞-categories for oplax maps of cospans

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Exercise 3.4.ii, p. 82](https://math.jhu.edu/~eriehl/elements.pdf#page=96).
The identity and composite oplax maps of cospans induce the identity and composite
of their comma maps up to isomorphism over both specified legs. The composition law
applies to any two comma maps that realize the given pasted cells.

The proof uses Mathlib's
[whiskering, associators and unitors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61-L89)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strictness laws and transport under whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and the
[bicategory coherence tactic](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Tactic/CategoryTheory/Bicategory/Basic.lean#L42-L57)
by Yuma Mizuno (copyright (c) 2024 Yuma Mizuno).
The proof also uses
[arrow objects and their injectivity at fixed endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L102)
and [transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160)
by Markus Himmel (copyright (c) 2020 Markus Himmel), and
[equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).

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

section Bicategory

variable {L : Type*} [Bicategory L]
variable {A B C A' B' C' A'' B'' C'' X Y : L}
variable {f : B ⟶ A} {g : C ⟶ A} {f' : B' ⟶ A'} {g' : C' ⟶ A'}
variable {f'' : B'' ⟶ A''} {g'' : C'' ⟶ A''}
variable {p : A ⟶ A'} {q : B ⟶ B'} {r : C ⟶ C'}
variable {p' : A' ⟶ A''} {q' : B' ⟶ B''} {r' : C' ⟶ C''}

/-- The left cell of the identity oplax map of cospans. -/
@[expose] def oplaxCospanIdLeft (f : B ⟶ A) : 𝟙 B ≫ f ⟶ f ≫ 𝟙 A :=
  (λ_ f).hom ≫ (ρ_ f).inv

/-- The right cell of the identity oplax map of cospans. -/
@[expose] def oplaxCospanIdRight (g : C ⟶ A) : g ≫ 𝟙 A ⟶ 𝟙 C ≫ g :=
  (ρ_ g).hom ≫ (λ_ g).inv

/-- Paste the left cells of two composable oplax maps of cospans. -/
@[expose] def oplaxCospanCompLeft (β : q ≫ f' ⟶ f ≫ p) (β' : q' ≫ f'' ⟶ f' ≫ p') :
    (q ≫ q') ≫ f'' ⟶ f ≫ (p ≫ p') :=
  (α_ q q' f'').hom ≫ (q ◁ β') ≫ (α_ q f' p').inv ≫ (β ▷ p') ≫ (α_ f p p').hom

/-- Paste the right cells of two composable oplax maps of cospans. -/
@[expose] def oplaxCospanCompRight (γ : g ≫ p ⟶ r ≫ g') (γ' : g' ≫ p' ⟶ r' ≫ g'') :
    g ≫ (p ≫ p') ⟶ (r ≫ r') ≫ g'' :=
  (α_ g p p').inv ≫ (γ ▷ p') ≫ (α_ r g' p').hom ≫ (r ◁ γ') ≫ (α_ r r' g'').inv

private theorem oplaxCospanPastedCell_id (b : X ⟶ B) (c : X ⟶ C) (δ : b ≫ f ⟶ c ≫ g) :
    oplaxCospanPastedCell b c (𝟙 A) (𝟙 B) (𝟙 C)
      (oplaxCospanIdLeft f) δ (oplaxCospanIdRight g) =
    ((ρ_ b).hom ▷ f) ≫ δ ≫ ((ρ_ c).inv ▷ g) := by
  unfold oplaxCospanPastedCell oplaxCospanIdLeft oplaxCospanIdRight
  bicategory

private theorem oplaxCospanPastedCell_comp (b : X ⟶ B) (c : X ⟶ C)
    (β : q ≫ f' ⟶ f ≫ p) (δ : b ≫ f ⟶ c ≫ g) (γ : g ≫ p ⟶ r ≫ g')
    (β' : q' ≫ f'' ⟶ f' ≫ p') (γ' : g' ≫ p' ⟶ r' ≫ g'') :
    oplaxCospanPastedCell b c (p ≫ p') (q ≫ q') (r ≫ r')
      (oplaxCospanCompLeft β β') δ (oplaxCospanCompRight γ γ') =
    ((α_ b q q').inv ▷ f'') ≫
      oplaxCospanPastedCell (b ≫ q) (c ≫ r) p' q' r' β'
        (oplaxCospanPastedCell b c p q r β δ γ) γ' ≫ ((α_ c r r').hom ▷ g'') := by
  unfold oplaxCospanPastedCell oplaxCospanCompLeft oplaxCospanCompRight
  bicategory

private theorem whiskerLeft_oplaxCospanPastedCell (a : Y ⟶ X) (b : X ⟶ B) (c : X ⟶ C)
    (β : q ≫ f' ⟶ f ≫ p) (δ : b ≫ f ⟶ c ≫ g) (γ : g ≫ p ⟶ r ≫ g') :
    a ◁ oplaxCospanPastedCell b c p q r β δ γ =
      (α_ a (b ≫ q) f').inv ≫ ((α_ a b q).inv ▷ f') ≫
        oplaxCospanPastedCell (a ≫ b) (a ≫ c) p q r β
          ((α_ a b f).hom ≫ (a ◁ δ) ≫ (α_ a c g).inv) γ ≫
        ((α_ a c r).hom ▷ g') ≫ (α_ a (c ≫ r) g').hom := by
  unfold oplaxCospanPastedCell
  bicategory

end Bicategory

section Strict

-- For strict bicategories the structural isomorphisms are endpoint transports.
-- Work in the arrow category to compare the cells when those endpoints are only propositionally equal.

variable {L : Type*} [Bicategory L] [Bicategory.Strict L]
variable {X Y A B C A' B' C' A'' B'' C'' : L}
variable {f : B ⟶ A} {g : C ⟶ A} {f' : B' ⟶ A'} {g' : C' ⟶ A'}
variable {f'' : B'' ⟶ A''} {g'' : C'' ⟶ A''}
variable {p : A ⟶ A'} {q : B ⟶ B'} {r : C ⟶ C'}
variable {p' : A' ⟶ A''} {q' : B' ⟶ B''} {r' : C' ⟶ C''}

private theorem arrow_mk_oplaxCospanPastedCell_id (b : X ⟶ B) (c : X ⟶ C)
    (δ : b ≫ f ⟶ c ≫ g) :
    Arrow.mk (oplaxCospanPastedCell b c (𝟙 A) (𝟙 B) (𝟙 C)
      (oplaxCospanIdLeft f) δ (oplaxCospanIdRight g)) = Arrow.mk δ := by
  simp only [oplaxCospanPastedCell_id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, Bicategory.eqToHom_whiskerRight, Arrow.arrow_mk_eqToHom_comp,
    Arrow.arrow_mk_comp_eqToHom]

private theorem arrow_mk_oplaxCospanPastedCell_comp (b : X ⟶ B) (c : X ⟶ C)
    (β : q ≫ f' ⟶ f ≫ p) (δ : b ≫ f ⟶ c ≫ g) (γ : g ≫ p ⟶ r ≫ g')
    (β' : q' ≫ f'' ⟶ f' ≫ p') (γ' : g' ≫ p' ⟶ r' ≫ g'') :
    Arrow.mk (oplaxCospanPastedCell b c (p ≫ p') (q ≫ q') (r ≫ r')
      (oplaxCospanCompLeft β β') δ (oplaxCospanCompRight γ γ')) =
    Arrow.mk (oplaxCospanPastedCell (b ≫ q) (c ≫ r) p' q' r' β'
      (oplaxCospanPastedCell b c p q r β δ γ) γ') := by
  simp only [oplaxCospanPastedCell_comp, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, Bicategory.eqToHom_whiskerRight, Arrow.arrow_mk_eqToHom_comp,
    Arrow.arrow_mk_comp_eqToHom]

private theorem arrow_mk_oplaxCospanPastedCell_congr {b b' : X ⟶ B} {c c' : X ⟶ C}
    {δ : b ≫ f ⟶ c ≫ g} {δ' : b' ≫ f ⟶ c' ≫ g} (hb : b = b') (hc : c = c')
    (hδ : Arrow.mk δ = Arrow.mk δ') (β : q ≫ f' ⟶ f ≫ p) (γ : g ≫ p ⟶ r ≫ g') :
    Arrow.mk (oplaxCospanPastedCell b c p q r β δ γ) =
      Arrow.mk (oplaxCospanPastedCell b' c' p q r β δ' γ) := by
  subst b' c'
  rw [(Arrow.mk_inj _ _).1 hδ]

private theorem arrow_mk_whiskerLeft_oplaxCospanPastedCell (a : Y ⟶ X) (b : X ⟶ B) (c : X ⟶ C)
    (β : q ≫ f' ⟶ f ≫ p) (δ : b ≫ f ⟶ c ≫ g) (γ : g ≫ p ⟶ r ≫ g') :
    Arrow.mk (a ◁ oplaxCospanPastedCell b c p q r β δ γ) =
      Arrow.mk (oplaxCospanPastedCell (a ≫ b) (a ≫ c) p q r β
        ((α_ a b f).hom ≫ (a ◁ δ) ≫ (α_ a c g).inv) γ) := by
  simp only [whiskerLeft_oplaxCospanPastedCell, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, Bicategory.eqToHom_whiskerRight, Arrow.arrow_mk_eqToHom_comp,
    ← Category.assoc, eqToHom_trans, Arrow.arrow_mk_comp_eqToHom]

end Strict

section InfinityCosmos

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
variable {A B C A' B' C' A'' B'' C'' X : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A)
variable (f' : B' ⟶ A') (g' : C' ⟶ A') (f'' : B'' ⟶ A'') (g'' : C'' ⟶ A'')
variable (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C')
variable (p' : A' ⟶ A'') (q' : B' ⟶ B'') (r' : C' ⟶ C'')
variable (β : ofHom q ≫ ofHom f' ⟶ ofHom f ≫ ofHom p)
variable (γ : ofHom g ≫ ofHom p ⟶ ofHom r ≫ ofHom g')
variable (β' : ofHom q' ≫ ofHom f'' ⟶ ofHom f' ≫ ofHom p')
variable (γ' : ofHom g' ≫ ofHom p' ⟶ ofHom r' ≫ ofHom g'')

local notation "P" => ofHom (K.commaP0 f g)
local notation "Q" => ofHom (K.commaP1 f g)
local notation "P'" => ofHom (K.commaP0 f' g')
local notation "Q'" => ofHom (K.commaP1 f' g')
local notation "b" => P ≫ ofHom q
local notation "c" => Q ≫ ofHom r
local notation "b'" => P' ≫ ofHom q'
local notation "c'" => Q' ≫ ofHom r'
local notation "b''" => P ≫ ofHom (q ≫ q')
local notation "c''" => Q ≫ ofHom (r ≫ r')
local notation "φ" => K.commaCell f g
local notation "φ'" => K.commaCell f' g'
local notation "φ''" => K.commaCell f'' g''

private theorem arrow_mk_commaPastedCell {s : of X ⟶ of B} {t : of X ⟶ of C}
    (a : CommaMap K f g s t) :
    Arrow.mk (commaPastedCell K f g s t a) = Arrow.mk (a.hom ◁ φ) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ φ) _

/-- The actual identity of the comma object, with the legs of the identity oplax map. -/
@[expose] noncomputable def commaMapIdentity :
    CommaMap K f g (P ≫ ofHom (𝟙 B)) (Q ≫ ofHom (𝟙 C)) where
  hom := 𝟙 _
  fac₀ := (Bicategory.Strict.id_comp P).trans (Bicategory.Strict.comp_id P).symm
  fac₁ := (Bicategory.Strict.id_comp Q).trans (Bicategory.Strict.comp_id Q).symm

/-- The identity induces the actual identity of the comma object up to fibered isomorphism. -/
theorem oplaxCommaMap_identity :
    CommaFiberedIso K f g (P ≫ ofHom (𝟙 B)) (Q ≫ ofHom (𝟙 C)) (commaMapIdentity K f g)
      (oplaxCommaMap K f g f g (𝟙 _) (𝟙 _) (𝟙 _)
        (oplaxCospanIdLeft (ofHom f)) (oplaxCospanIdRight (ofHom g))) := by
  apply (commaFiberedIso_oplaxCommaMap_iff K f g f g (𝟙 _) (𝟙 _) (𝟙 _) _ _ _).2
  apply (Arrow.mk_inj _ _).1
  unfold oplaxCommaCell
  rw [arrow_mk_commaPastedCell]
  change Arrow.mk ((𝟙 _) ◁ φ) = Arrow.mk
    (oplaxCospanPastedCell P Q (𝟙 _) (𝟙 _) (𝟙 _)
      (oplaxCospanIdLeft (ofHom f)) φ (oplaxCospanIdRight (ofHom g)))
  rw [arrow_mk_oplaxCospanPastedCell_id (f := ofHom f) (g := ofHom g) P Q φ]
  simp only [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  rfl

variable (a : CommaMap K f' g' (ofHom (K.commaP0 f g) ≫ ofHom q)
    (ofHom (K.commaP1 f g) ≫ ofHom r))
  (a' : CommaMap K f'' g'' (ofHom (K.commaP0 f' g') ≫ ofHom q')
    (ofHom (K.commaP1 f' g') ≫ ofHom r'))

/-- Compose the underlying maps and use the legs of the composite oplax map. -/
@[expose] noncomputable def commaMapOplaxComp : CommaMap K f'' g'' b'' c'' where
  hom := a.hom ≫ a'.hom
  fac₀ := by
    rw [Bicategory.Strict.assoc, a'.fac₀]
    exact (Bicategory.Strict.assoc a.hom P' (ofHom q')).symm.trans
      ((congrArg (· ≫ ofHom q') a.fac₀).trans (Bicategory.Strict.assoc P (ofHom q) (ofHom q')))
  fac₁ := by
    rw [Bicategory.Strict.assoc, a'.fac₁]
    exact (Bicategory.Strict.assoc a.hom Q' (ofHom r')).symm.trans
      ((congrArg (· ≫ ofHom r') a.fac₁).trans (Bicategory.Strict.assoc Q (ofHom r) (ofHom r')))

/-- The composite of any two realizations of the given pastings is fibered isomorphic
to the chosen map of the composite oplax cospan map. -/
theorem oplaxCommaMap_composition
    (ha : commaPastedCell K f' g' b c a = oplaxCommaCell K f g f' g' p q r β γ)
    (ha' : commaPastedCell K f'' g'' b' c' a' = oplaxCommaCell K f' g' f'' g'' p' q' r' β' γ') :
    CommaFiberedIso K f'' g'' b'' c'' (commaMapOplaxComp K f g f' g' f'' g'' q r q' r' a a')
      (oplaxCommaMap K f g f'' g'' (p ≫ p') (q ≫ q') (r ≫ r')
        (oplaxCospanCompLeft β β') (oplaxCospanCompRight γ γ')) := by
  apply (commaFiberedIso_oplaxCommaMap_iff K f g f'' g'' (p ≫ p') (q ≫ q') (r ≫ r') _ _ _).2
  apply (Arrow.mk_inj _ _).1
  unfold oplaxCommaCell
  rw [arrow_mk_commaPastedCell]
  change _ = Arrow.mk (oplaxCospanPastedCell P Q (ofHom p ≫ ofHom p')
    (ofHom q ≫ ofHom q') (ofHom r ≫ ofHom r')
    (oplaxCospanCompLeft β β') φ (oplaxCospanCompRight γ γ'))
  rw [arrow_mk_oplaxCospanPastedCell_comp (f := ofHom f) (g := ofHom g)
    (f' := ofHom f') (g' := ofHom g') (f'' := ofHom f'') (g'' := ofHom g'')
    P Q β φ γ β' γ']
  change Arrow.mk ((a.hom ≫ a'.hom) ◁ φ'') = _
  -- Replace the second comma pasting before using the first map's projection equalities.
  have h' : Arrow.mk (a'.hom ◁ φ'') =
      Arrow.mk (oplaxCospanPastedCell P' Q' (ofHom p') (ofHom q') (ofHom r') β' φ' γ') :=
    (arrow_mk_commaPastedCell K f'' g'' a').symm.trans (congrArg Arrow.mk ha')
  rw [Bicategory.comp_whiskerLeft]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  let whisker (δ : Arrow (of (K.comma f' g') ⟶ of A'')) := Arrow.mk (a.hom ◁ δ.hom)
  refine (congrArg whisker h').trans ?_
  change Arrow.mk (a.hom ◁ oplaxCospanPastedCell P' Q' (ofHom p') (ofHom q') (ofHom r')
    β' φ' γ') = _
  rw [arrow_mk_whiskerLeft_oplaxCospanPastedCell (f := ofHom f') (g := ofHom g')
    (f' := ofHom f'') (g' := ofHom g'') a.hom P' Q' β' φ' γ']
  apply arrow_mk_oplaxCospanPastedCell_congr (f := ofHom f') (g := ofHom g')
    (f' := ofHom f'') (g' := ofHom g'') a.fac₀ a.fac₁ _ β' γ'
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  exact (arrow_mk_commaPastedCell K f' g' a).symm.trans (congrArg Arrow.mk ha)

end InfinityCosmos

end LeanFormalizations.InfinityCosmos
