module

public import RiehlVerity.InfinityCosmos.CosmologicalComma
public import RiehlVerity.InfinityCosmos.RightLiftingCommaMap

/-!
# Cosmological functors preserve right lifting comma maps

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Corollary 3.5.7, proof, p. 86](https://math.jhu.edu/~eriehl/elements.pdf#page=100)
and [Theorem 3.5.3, equation (3.5.4), p. 83](https://math.jhu.edu/~eriehl/elements.pdf#page=97).
For a [cosmological functor](https://math.jhu.edu/~eriehl/elements.pdf#page=42), the comma
comparisons transport any map realizing the pasting equation to a realization for the
image lifting cell. The source comparison uses the underlying functor's identity law.

We use Mathlib's
[functor laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Basic.lean#L45-L56)
by Tim Baumann, Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison),
[inverse laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L54-L68)
and [composition of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L130-L143)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn (copyright (c) 2017 Kim Morrison),
and [equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [equality isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L219)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
The [injectivity of arrow objects at fixed endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L74-L102),
[transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L160)
and [action on arrow categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L354)
are by Markus Himmel (copyright (c) 2020 Markus Himmel).

The [whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L74-L116),
[precomposition and postcomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L463-L483)
and [strictness laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L39-L78)
are by Yuma Mizuno (copyright (c) 2021 and 2022 Yuma Mizuno).
The [pseudofunctor compositor and whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Pseudofunctor.lean#L59-L67)
are by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno),
the [strict compositor formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/StrictPseudofunctor.lean#L42-L48)
is by Calle Sönne (copyright (c) 2025 Calle Sönne), and the
[image of an equality 2-cell](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Prelax.lean#L202-L205)
is from the file by Yuma Mizuno and Calle Sönne (copyright (c) 2024 Calle Sönne).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory SimplicialCategory
open scoped Bicategory

universe v u w

namespace LeanFormalizations.CosmologicalFunctor

open InfinityCosmos HomotopyTwoCategory

noncomputable section

variable {E : Type u} {D : Type w} [Category.{v} E] [Category.{v} D]
  [SimplicialCategory E] [SimplicialCategory D]
variable {K : InfinityCosmos E} {L : InfinityCosmos D} (F : CosmologicalFunctor K L)
variable {A B C : E}

local notation "G" => underlyingFunctor F.enriched
local notation "H" => F.homotopyTwoFunctor

private def commaIsoOfEq (f : B ⟶ A) (g : C ⟶ A)
    {f' : (G).obj B ⟶ (G).obj A} (h : (G).map f = f') :
    (G).obj (K.comma f g) ≅ L.comma f' ((G).map g) :=
  F.commaIso f g ≪≫ eqToIso (congrArg (fun k ↦ L.comma k ((G).map g)) h)

set_option backward.isDefEq.respectTransparency false in
private theorem commaIsoOfEq_hom_p0 (f : B ⟶ A) (g : C ⟶ A)
    {f' : (G).obj B ⟶ (G).obj A} (h : (G).map f = f') :
    (commaIsoOfEq F f g h).hom ≫ L.commaP0 f' ((G).map g) = (G).map (K.commaP0 f g) := by
  subst f'
  simpa [commaIsoOfEq] using F.commaIso_hom_commaP0 f g

set_option backward.isDefEq.respectTransparency false in
private theorem commaIsoOfEq_hom_p1 (f : B ⟶ A) (g : C ⟶ A)
    {f' : (G).obj B ⟶ (G).obj A} (h : (G).map f = f') :
    (commaIsoOfEq F f g h).hom ≫ L.commaP1 f' ((G).map g) = (G).map (K.commaP1 f g) := by
  subst f'
  simpa [commaIsoOfEq] using F.commaIso_hom_commaP1 f g

set_option backward.isDefEq.respectTransparency false in
private theorem map_commaCellOfEq (f : B ⟶ A) (g : C ⟶ A)
    {f' : (G).obj B ⟶ (G).obj A} (h : (G).map f = f') :
    Arrow.mk ((H).map₂ (K.commaCell f g)) =
      Arrow.mk (ofHom (commaIsoOfEq F f g h).hom ◁ L.commaCell f' ((G).map g)) := by
  subst f'
  have he : (commaIsoOfEq F f g rfl).hom = (F.commaIso f g).hom := by
    simp only [commaIsoOfEq, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]
  rw [he]
  exact F.map_commaCell f g

/-- The comma comparison for a right representation, using preservation of the identity leg. -/
def rightRepresentationIso (r : C ⟶ B) :
    (G).obj (K.comma (𝟙 B) r) ≅ L.comma (𝟙 ((G).obj B)) ((G).map r) :=
  commaIsoOfEq F (𝟙 B) r ((G).map_id B)

/-- The right representation comparison recovers the image of the domain projection. -/
@[reassoc]
theorem rightRepresentationIso_hom_commaP0 (r : C ⟶ B) :
    (F.rightRepresentationIso r).hom ≫ L.commaP0 (𝟙 ((G).obj B)) ((G).map r) =
      (G).map (K.commaP0 (𝟙 B) r) :=
  commaIsoOfEq_hom_p0 F (𝟙 B) r ((G).map_id B)

/-- The right representation comparison recovers the image of the codomain projection. -/
@[reassoc]
theorem rightRepresentationIso_hom_commaP1 (r : C ⟶ B) :
    (F.rightRepresentationIso r).hom ≫ L.commaP1 (𝟙 ((G).obj B)) ((G).map r) =
      (G).map (K.commaP1 (𝟙 B) r) :=
  commaIsoOfEq_hom_p1 F (𝟙 B) r ((G).map_id B)

variable (f : B ⟶ A) (g : C ⟶ A) (r : C ⟶ B)
variable (ρ : ofHom r ≫ ofHom f ⟶ ofHom g)

local notation "p₀" => ofHom (K.commaP0 (𝟙 B) r)
local notation "p₁" => ofHom (K.commaP1 (𝟙 B) r)
local notation "e₀" => F.rightRepresentationIso r
local notation "e₁" => F.commaIso f g

/-- The image lifting cell with source reindexed along the compositor. -/
@[expose] def mapRightLiftingCell :
    ofHom ((G).map r) ≫ ofHom ((G).map f) ⟶ ofHom ((G).map g) :=
  ((H).mapComp (ofHom r) (ofHom f)).inv ≫ (H).map₂ ρ

set_option backward.isDefEq.respectTransparency false in
/-- The image comma map, with its two projections fixed by the comma comparisons. -/
def mapRightLiftingCommaMap (y : CommaMap K f g p₀ p₁) :
    CommaMap L ((G).map f) ((G).map g)
      (ofHom (L.commaP0 (𝟙 ((G).obj B)) ((G).map r)))
      (ofHom (L.commaP1 (𝟙 ((G).obj B)) ((G).map r))) where
  hom := ofHom ((e₀).inv ≫ (G).map y.hom ≫ (e₁).hom)
  fac₀ := by
    change ((e₀).inv ≫ (G).map y.hom ≫ (e₁).hom) ≫ L.commaP0 ((G).map f) ((G).map g) = _
    rw [Category.assoc, Category.assoc, F.commaIso_hom_commaP0, ← Functor.map_comp]
    have h : y.hom ≫ K.commaP0 f g = K.commaP0 (𝟙 B) r := y.fac₀
    rw [h, ← F.rightRepresentationIso_hom_commaP0, Iso.inv_hom_id_assoc]
  fac₁ := by
    change ((e₀).inv ≫ (G).map y.hom ≫ (e₁).hom) ≫ L.commaP1 ((G).map f) ((G).map g) = _
    rw [Category.assoc, Category.assoc, F.commaIso_hom_commaP1, ← Functor.map_comp]
    have h : y.hom ≫ K.commaP1 f g = K.commaP1 (𝟙 B) r := y.fac₁
    rw [h, ← F.rightRepresentationIso_hom_commaP1, Iso.inv_hom_id_assoc]

/-- The underlying map is the image of the source map conjugated by the comparisons. -/
theorem mapRightLiftingCommaMap_hom (y : CommaMap K f g p₀ p₁) :
    (F.mapRightLiftingCommaMap f g r y).hom =
      ofHom ((e₀).inv ≫ (G).map y.hom ≫ (e₁).hom) := by
  rfl

private theorem arrow_mk_comp_congr {T : Type*} [Category T] {X Y Z X' Y' Z' : T}
    {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'}
    (ha : Arrow.mk a = Arrow.mk a') (hb : Arrow.mk b = Arrow.mk b') :
    Arrow.mk (a ≫ b) = Arrow.mk (a' ≫ b') := by
  obtain ⟨hX, hY, ea⟩ := (Arrow.mk_eq_mk_iff _ _).mp ha
  obtain ⟨_, hZ, eb⟩ := (Arrow.mk_eq_mk_iff _ _).mp hb
  refine (Arrow.mk_eq_mk_iff _ _).mpr ⟨hX, hZ, ?_⟩
  -- The two transports of the common endpoint cancel in the composite.
  rw [ea, eb]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem map_whiskerLeft_commaCell {X : E} (x : X ⟶ K.comma f g) :
    Arrow.mk ((H).map₂ (ofHom x ◁ K.commaCell f g)) =
      Arrow.mk (ofHom ((G).map x ≫ (e₁).hom) ◁ L.commaCell ((G).map f) ((G).map g)) := by
  simp only [(H).map₂_whisker_left, (H).mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  refine (congrArg (Bicategory.precomp (of ((G).obj A)) ((H).map (ofHom x))).mapArrow.obj
    (F.map_commaCell f g)).trans ?_
  change Arrow.mk (ofHom ((G).map x) ◁
      (ofHom (e₁).hom ◁ L.commaCell ((G).map f) ((G).map g))) =
    Arrow.mk ((ofHom ((G).map x) ≫ ofHom (e₁).hom) ◁ L.commaCell ((G).map f) ((G).map g))
  simp only [Bicategory.comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

set_option backward.isDefEq.respectTransparency false in
private theorem map_rightRepresentationCell :
    Arrow.mk ((H).map₂ (rightRepresentationCell K r)) =
      Arrow.mk (ofHom (e₀).hom ◁ rightRepresentationCell L ((G).map r)) := by
  simp only [rightRepresentationCell, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv,
    (H).map₂_comp, PrelaxFunctor.map₂_eqToHom, Bicategory.whiskerLeft_comp,
    Bicategory.whiskerLeft_eqToHom, Arrow.arrow_mk_eqToHom_comp]
  exact map_commaCellOfEq F (𝟙 B) r ((G).map_id B)

set_option backward.isDefEq.respectTransparency false in
private theorem map_rightLiftingCommaCell :
    Arrow.mk ((H).map₂ (rightLiftingCommaCell K f g r ρ)) =
      Arrow.mk (ofHom (e₀).hom ◁ rightLiftingCommaCell L ((G).map f) ((G).map g)
        ((G).map r) (F.mapRightLiftingCell f g r ρ)) := by
  simp only [rightLiftingCommaCell_eq, (H).map₂_comp, Bicategory.whiskerLeft_comp]
  apply arrow_mk_comp_congr
  · simp only [(H).map₂_whisker_right, (H).mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
      Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
    refine (congrArg (Bicategory.postcomp (of ((G).obj (K.comma (𝟙 B) r)))
      ((H).map (ofHom f))).mapArrow.obj (map_rightRepresentationCell F r)).trans ?_
    change Arrow.mk ((ofHom (e₀).hom ◁ rightRepresentationCell L ((G).map r)) ▷
      ofHom ((G).map f)) = _
    simp only [Bicategory.whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
      eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  · simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, (H).map₂_whisker_left,
      (H).mapComp_eq_eqToIso, eqToIso.inv, PrelaxFunctor.map₂_eqToHom,
      Bicategory.whiskerLeft_eqToHom, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
    rw [Bicategory.comp_whiskerLeft_symm]
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
    rw [F.rightRepresentationIso_hom_commaP1]
    simp only [mapRightLiftingCell, (H).mapComp_eq_eqToIso, eqToIso.inv,
      Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, Arrow.arrow_mk_eqToHom_comp]
    rfl

private theorem arrow_mk_commaPastedCell {X : Type*} [Category.{v} X] [SimplicialCategory X]
    (M : InfinityCosmos X) {U V W T : X} (j : V ⟶ U) (k : W ⟶ U)
    {b : of T ⟶ of V} {c : of T ⟶ of W} (a : CommaMap M j k b c) :
    Arrow.mk (commaPastedCell M j k b c a) = Arrow.mk (a.hom ◁ M.commaCell j k) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ M.commaCell j k) _

set_option backward.isDefEq.respectTransparency false in
/-- The transported image of any realization of (3.5.4) realizes that equation for the image cell. -/
theorem mapRightLiftingCommaMap_pastedCell (y : CommaMap K f g p₀ p₁)
    (hy : commaPastedCell K f g p₀ p₁ y = rightLiftingCommaCell K f g r ρ) :
    commaPastedCell L ((G).map f) ((G).map g)
        (ofHom (L.commaP0 (𝟙 ((G).obj B)) ((G).map r)))
        (ofHom (L.commaP1 (𝟙 ((G).obj B)) ((G).map r)))
        (F.mapRightLiftingCommaMap f g r y) =
      rightLiftingCommaCell L ((G).map f) ((G).map g) ((G).map r)
        (F.mapRightLiftingCell f g r ρ) := by
  have hy' : Arrow.mk (y.hom ◁ K.commaCell f g) =
      Arrow.mk (rightLiftingCommaCell K f g r ρ) :=
    (arrow_mk_commaPastedCell K f g y).symm.trans (congrArg Arrow.mk hy)
  have h := congrArg ((H).mapFunctor (of (K.comma (𝟙 B) r)) (of A)).mapArrow.obj hy'
  change Arrow.mk ((H).map₂ (y.hom ◁ K.commaCell f g)) =
    Arrow.mk ((H).map₂ (rightLiftingCommaCell K f g r ρ)) at h
  -- First compare over the image of the source comma object.
  have he := (map_whiskerLeft_commaCell F f g y.hom).symm.trans
    (h.trans (map_rightLiftingCommaCell F f g r ρ))
  apply (Arrow.mk_inj _ _).mp
  rw [arrow_mk_commaPastedCell, F.mapRightLiftingCommaMap_hom]
  change Arrow.mk ((ofHom (e₀).inv ≫ ofHom ((G).map y.hom ≫ (e₁).hom)) ◁
    L.commaCell ((G).map f) ((G).map g)) = _
  rw [Bicategory.comp_whiskerLeft]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  -- Precompose with the inverse comparison to work over the chosen target comma object.
  refine (congrArg (Bicategory.precomp (of ((G).obj A)) (ofHom (e₀).inv)).mapArrow.obj he).trans ?_
  change Arrow.mk (ofHom (e₀).inv ◁ ofHom (e₀).hom ◁
    rightLiftingCommaCell L ((G).map f) ((G).map g) ((G).map r)
      (F.mapRightLiftingCell f g r ρ)) = _
  rw [Bicategory.comp_whiskerLeft_symm]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  rw [Iso.inv_hom_id]
  simp only [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

/-- The transported image of the chosen source comparison realizes the image lifting cell. -/
theorem mapRightLiftingCommaMap_chosen_pastedCell :
    commaPastedCell L ((G).map f) ((G).map g)
        (ofHom (L.commaP0 (𝟙 ((G).obj B)) ((G).map r)))
        (ofHom (L.commaP1 (𝟙 ((G).obj B)) ((G).map r)))
        (F.mapRightLiftingCommaMap f g r (rightLiftingCommaMap K f g r ρ)) =
      rightLiftingCommaCell L ((G).map f) ((G).map g) ((G).map r)
        (F.mapRightLiftingCell f g r ρ) :=
  F.mapRightLiftingCommaMap_pastedCell f g r ρ _ (rightLiftingCommaMap_pastedCell K f g r ρ)

end

end LeanFormalizations.CosmologicalFunctor
