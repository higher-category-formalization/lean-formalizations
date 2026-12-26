module

public import RiehlVerity.InfinityCosmos.BrownFactorization
public import RiehlVerity.InfinityCosmos.CommaEquivalence
public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryIsofibration
public import RiehlVerity.InfinityCosmos.OplaxCommaChange
public import RiehlVerity.InfinityCosmos.OplaxCommaFunctoriality
public import RiehlVerity.InfinityCosmos.StrictCommaComparison

/-!
# Rectifying a pseudocommutative map of cospans

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Exercise 3.4.iii, p. 82](https://math.jhu.edu/~eriehl/elements.pdf#page=96).
Apply [Brown factorization, Lemma 1.2.19](https://math.jhu.edu/~eriehl/elements.pdf#page=37)
to the target legs and lift the resulting invertible cells by
[Proposition 1.4.9](https://math.jhu.edu/~eriehl/elements.pdf#page=50).
The target change induces an equivalence by
[Proposition 3.4.5](https://math.jhu.edu/~eriehl/elements.pdf#page=91).
Its composite with the chosen map of
[Observation 3.4.8](https://math.jhu.edu/~eriehl/elements.pdf#page=94) is isomorphic
to the strict pullback map over the two whiskered lifts.

The proof uses Mathlib's
[whiskering of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L225-L259)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[equality morphisms and their composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [equality isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton), and
[inverses of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L248-L257)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
variable (K : InfinityCosmos D)

/-- The strict square from a leg to its Brown replacement over the identity of the apex. -/
theorem brownSection_square {X Y : D} (k : X ⟶ Y) :
    k ≫ 𝟙 Y = brownSection K k ≫ brownProjection K k :=
  (Category.comp_id k).trans (brownSection_projection K k).symm

variable {A B C A' B' C' : D} (f : B ⟶ A) (g : C ⟶ A) (f' : B' ⟶ A') (g' : C' ⟶ A')
variable (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C')
variable (β : ofHom q ≫ ofHom f' ≅ ofHom f ≫ ofHom p) (γ : ofHom g ≫ ofHom p ≅ ofHom r ≫ ofHom g')

local notation "sf" => brownSection K f'
local notation "sg" => brownSection K g'
local notation "tf" => brownProjection K f'
local notation "tg" => brownProjection K g'
local notation "sf_square" => brownSection_square K f'
local notation "sg_square" => brownSection_square K g'
local notation "pStar" => (p ≫ 𝟙 A')
local notation "βS" => eqToHom (C := (of B' ⟶ of A'))
  (congrArg (ofHom (A := B') (B := A')) (Eq.symm sf_square))
local notation "γS" => eqToHom (C := (of C' ⟶ of A'))
  (congrArg (ofHom (A := C') (B := A')) sg_square)
local notation "βc" => oplaxCospanCompLeft (L := HomotopyTwoCategory D)
  (f := ofHom f) (f' := ofHom f') (f'' := ofHom tf)
  (p := ofHom p) (q := ofHom q) (p' := ofHom (𝟙 A')) (q' := ofHom sf) (Iso.hom β) βS
local notation "γc" => oplaxCospanCompRight (L := HomotopyTwoCategory D)
  (g := ofHom g) (g' := ofHom g') (g'' := ofHom tg)
  (p := ofHom p) (r := ofHom r) (p' := ofHom (𝟙 A')) (r' := ofHom sg) (Iso.hom γ) γS
local notation "p₀" => ofHom (commaP0 K f g)
local notation "p₁" => ofHom (commaP1 K f g)
local notation "a" => oplaxCommaMap K f g f' g' p q r (Iso.hom β) (Iso.hom γ)
local notation "S" => commaMapStrict K f' g' tf tg sg (𝟙 A') sf sg_square sf_square
local notation "aS" => commaMapOplaxComp K f g f' g' tf tg q r sf sg a S

/-- Rectify a pseudocommutative map of cospans by Brown replacement of the target legs.
The new outer maps lift the composite cells with their respective orientations.
The composite of the chosen oplax map with the strict target change is isomorphic to
the strict map of the rectification, over the two whiskered lifts. -/
theorem exists_commaRectification :
    IsRepresentableEquivalence sf ∧ IsRepresentableEquivalence sg ∧
    IsRepresentableEquivalence (𝟙 A') ∧ K.isofibrations tf ∧ K.isofibrations tg ∧
    pStar = p ∧
    IsRepresentableEquivalence (commaMap K f' g' tf tg sg (𝟙 A') sf sg_square sf_square) ∧
    ∃ (q' : B ⟶ brownObject K f') (r' : C ⟶ brownObject K g')
      (hf : f ≫ pStar = q' ≫ tf) (hg : g ≫ pStar = r' ≫ tg)
      (i : ofHom (q ≫ sf) ≅ ofHom q') (j : ofHom (r ≫ sg) ≅ ofHom r'),
      (i.hom ▷ ofHom tf) ≫ eqToHom (congrArg ofHom hf).symm = βc ∧
      γc ≫ (j.hom ▷ ofHom tg) = eqToHom (congrArg ofHom hg) ∧
      CommaIsoOver K tf tg aS (commaMapStrict K f g tf tg r' pStar q' hg hf)
        (p₀ ◁ᵢ i) (p₁ ◁ᵢ j) := by
  have hsf := representableEquivalence_brownSection K f'
  have hsg := representableEquivalence_brownSection K g'
  have hId : IsRepresentableEquivalence (𝟙 A') := by
    intro X
    rw [(eCoyoneda SSet.{v} X).map_id]
    exact SSet.categoricalEquivalences.id_mem _
  have htf := isofibration_brownProjection K f'
  have htg := isofibration_brownProjection K g'
  have hS := isRepresentableEquivalence_commaMap K f' g' tf tg sg (𝟙 A') sf
    sg_square sf_square hsg hId hsf
  refine ⟨hsf, hsg, hId, htf, htg, Category.comp_id p, hS, ?_⟩
  let : IsIso βc := by
    unfold oplaxCospanCompLeft
    infer_instance
  let : IsIso γc := by
    unfold oplaxCospanCompRight
    infer_instance
  obtain ⟨q', hq', i, hi⟩ := exists_liftIso_of_isofibration K htf (asIso βc)
  -- The right composite cell is oriented towards the specified boundary lift.
  obtain ⟨r', hr', j, hj⟩ := exists_liftIso_of_isofibration K htg (asIso γc).symm
  have hf : f ≫ pStar = q' ≫ tf := hq'.symm
  have hg : g ≫ pStar = r' ≫ tg := hr'.symm
  have hβ : (i.hom ▷ ofHom tf) ≫ eqToHom (congrArg ofHom hf).symm = βc :=
    congrArg Iso.hom hi
  have hγ : γc ≫ (j.hom ▷ ofHom tg) = eqToHom (congrArg ofHom hg) := by
    have h : (j.hom ▷ ofHom tg) ≫ eqToHom (congrArg ofHom hg).symm = inv γc :=
      congrArg Iso.hom hj
    apply (cancel_mono (eqToHom (congrArg ofHom hg).symm)).1
    rw [Category.assoc, h]
    have he : ofHom g ≫ ofHom pStar = ofHom r' ≫ ofHom tg := congrArg ofHom hg
    exact (IsIso.hom_inv_id γc).trans (eqToHom_trans he he.symm).symm
  refine ⟨q', r', hf, hg, i, j, hβ, hγ, ?_⟩
  have haS : commaPastedCell K tf tg _ _ aS =
      oplaxCommaCell K f g tf tg pStar (q ≫ sf) (r ≫ sg) βc γc :=
    (commaFiberedIso_oplaxCommaMap_iff K f g tf tg pStar (q ≫ sf) (r ≫ sg) βc γc aS).1
      (oplaxCommaMap_composition K f g f' g' tf tg p q r (𝟙 A') sf sg β.hom γ.hom βS γS a S
        (oplaxCommaMap_pastedCell K f g f' g' p q r β.hom γ.hom)
        (commaMapStrict_pastedCell K f' g' tf tg sg (𝟙 A') sf sg_square sf_square))
  exact oplaxCommaMap_change_of_pastedCell K f g tf tg pStar i j hβ hγ aS
    (commaMapStrict K f g tf tg r' pStar q' hg hf) haS
    (commaMapStrict_pastedCell K f g tf tg r' pStar q' hg hf)

end LeanFormalizations.InfinityCosmos
