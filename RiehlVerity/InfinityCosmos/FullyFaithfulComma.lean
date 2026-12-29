module

public import RiehlVerity.InfinityCosmos.CommaMap
public import RiehlVerity.InfinityCosmos.FullyFaithfulLifting
public import RiehlVerity.InfinityCosmos.RightLiftingCommaCriterion

import RiehlVerity.InfinityCosmos.StrictCommaComparison

/-!
# Fully faithful functors and comma ∞-categories

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Corollary 3.5.6, p. 85](https://math.jhu.edu/~eriehl/elements.pdf#page=99).
The identity lifting cell gives a comparison from the actual interval cotensor to the
self-comma object over the ordered square of the source. The enriched slice comparison
is an equivalence exactly when the identity lifts absolutely, or equivalently when
postcomposition is fully faithful on the homotopy categories of all functor spaces.
The [discussion on p. 86](https://math.jhu.edu/~eriehl/elements.pdf#page=100)
explains the quantification over generalized elements.

We use Mathlib's
[map of homotopy categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L536-L541)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and Emily Riehl),
[composition and cancellation for full faithfulness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L224-L249)
by Kim Morrison (copyright (c) 2018 Kim Morrison), and
[cancellation of bijective precomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Basic.lean#L351-L353)
by Johannes Hölzl and Mario Carneiro (copyright (c) 2016 Johannes Hölzl).
The
[bicategorical whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L116)
and
[strictness laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
are by Yuma Mizuno (copyright (c) 2021 and 2022 Yuma Mizuno).
The
[adjointification of bicategorical equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L279)
is by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
We also use
[transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160)
by Markus Himmel (copyright (c) 2020 Markus Himmel),
[equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton), and
[isos and extensionality in restricted overcategories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Comma.lean#L652-L662)
by Christian Merten (copyright (c) 2024 Christian Merten).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory Bicategory
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory AbsoluteLifting FullyFaithfulLifting

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B : D}
variable (K : InfinityCosmos D) (f : A ⟶ B)

/-- The actual postcomposition on homotopy categories of simplicial homs. -/
abbrev hFunPostcomp (X : D) (f : A ⟶ B) :
    (sHom X A).HomotopyCategory ⥤ (sHom X B).HomotopyCategory :=
  SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} X).map f)

include K in
/-- Full faithfulness of bicategorical postcomposition is full faithfulness of the
literal map of homotopy categories of simplicial homs. -/
theorem fullyFaithful_postcomp_iff_hFunPostcomp (X : D) :
    Nonempty (Bicategory.postcomp (of X) (ofHom f)).FullyFaithful ↔
      Nonempty (hFunPostcomp X f).FullyFaithful := by
  let := K.functorSpaceQuasicategory X A
  let F := Bicategory.postcomp (of X) (ofHom f)
  let G := hFunPostcomp X f
  let hA : (homFunctor X A).FullyFaithful := .ofFullyFaithful _
  let hB : (homFunctor X B).FullyFaithful := .ofFullyFaithful _
  have h : F ⋙ homFunctor X B = homFunctor X A ⋙ G :=
    postcomp_comp_homFunctor X f
  constructor
  · rintro ⟨hF⟩
    have hFG : (homFunctor X A ⋙ G).FullyFaithful := h ▸ hF.comp hB
    apply (Functor.FullyFaithful.nonempty_iff_map_bijective _).2
    intro a b
    obtain ⟨a, rfl⟩ := (homFunctor_obj_bijective X A).surjective a
    obtain ⟨b, rfl⟩ := (homFunctor_obj_bijective X A).surjective b
    exact (Function.Bijective.of_comp_iff _ (hA.map_bijective a b)).1
      (hFG.map_bijective a b)
  · rintro ⟨hG⟩
    have hFG : (F ⋙ homFunctor X B).FullyFaithful := h.symm ▸ hA.comp hG
    exact ⟨Functor.FullyFaithful.ofCompFaithful hFG⟩

/-- The interval cotensor over the ordered pair of its codomain and domain endpoints. -/
def intervalSlice (A : D) :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    K.Slice (A ⨯ A) :=
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  Slice.mk (prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1)
    ((K.cotensor Δ[1] A).intervalEndpoint 0)) (K.isofibration_intervalEndpointPair_of_cosmos A)

local notation "p₀" => ofHom (commaP0 K (𝟙 A) (𝟙 A))
local notation "p₁" => ofHom (commaP1 K (𝟙 A) (𝟙 A))
local notation "m" => commaMap K (𝟙 A) (𝟙 A) f f (𝟙 A) f (𝟙 A) rfl rfl

private def selfCommaMap : CommaMap K f f p₀ p₁ where
  hom := ofHom m
  fac₀ := by
    change m ≫ commaP0 K f f = commaP0 K (𝟙 A) (𝟙 A)
    rw [commaMap_p0, Category.comp_id]
  fac₁ := by
    change m ≫ commaP1 K f f = commaP1 K (𝟙 A) (𝟙 A)
    rw [commaMap_p1, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem selfCommaMap_whisker :
    Arrow.mk (ofHom m ◁ commaCell K f f) =
      Arrow.mk (commaCell K (𝟙 A) (𝟙 A) ▷ ofHom f) := by
  have h := congrArg Arrow.mk
    (commaMapStrict_pastedCell K (𝟙 A) (𝟙 A) f f (𝟙 A) f (𝟙 A) rfl rfl)
  simpa only [commaPastedCell, commaMapStrict, oplaxCommaCell, oplaxCospanPastedCell,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, ← Category.assoc, eqToHom_trans,
    Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_eqToHom_comp] using h

set_option backward.isDefEq.respectTransparency false in
private theorem selfCommaMap_pastedCell :
    commaPastedCell K f f p₀ p₁ (selfCommaMap K f) =
      rightLiftingCommaCell K f f (𝟙 A) (λ_ (ofHom f)).hom := by
  apply (Arrow.mk_inj _ _).1
  calc
    _ = Arrow.mk (ofHom m ◁ commaCell K f f) := by
      rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
      rfl
    _ = Arrow.mk (commaCell K (𝟙 A) (𝟙 A) ▷ ofHom f) := selfCommaMap_whisker K f
    _ = _ := by
      simp only [rightLiftingCommaCell_eq, rightRepresentationCell, comp_whiskerRight,
        Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
        Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom,
        eqToHom_trans, Arrow.arrow_mk_comp_eqToHom,
        Arrow.arrow_mk_eqToHom_comp]

private def commaIdentitySliceIso (A : D) :
    rightRepresentation K (𝟙 A) ≅ intervalSlice K A :=
  MorphismProperty.Over.isoMk (commaIdentityIso K A) (by
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    change (commaIdentityIso K A).hom ≫ prod.lift _ _ = commaProjection K (𝟙 A) (𝟙 A)
    rw [commaProjection_eq_prod_lift]
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, commaIdentityIso_hom_endpoint_one]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, commaIdentityIso_hom_endpoint_zero])

/-- The specified comparison from the interval cotensor to the self-comma object. -/
def fullyFaithfulCommaComparison : intervalSlice K A ⟶ commaSlice K f f :=
  Slice.homMk ((commaIdentityIso K A).inv ≫ m) (by
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    change ((commaIdentityIso K A).inv ≫ m) ≫ commaProjection K f f = prod.lift _ _
    rw [Category.assoc, commaMap_projection, prod.map_id_id, Category.comp_id,
      commaProjection_eq_prod_lift]
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, commaIdentityIso_inv_p1]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, commaIdentityIso_inv_p0])

/-- The comparison preserves the ordered pair of endpoints over the source square. -/
theorem fullyFaithfulCommaComparison_projection :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    (fullyFaithfulCommaComparison K f).left ≫ commaProjection K f f =
      prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1)
        ((K.cotensor Δ[1] A).intervalEndpoint 0) :=
  Slice.triangle (fullyFaithfulCommaComparison K f)

/-- On the domain leg, the comparison gives evaluation at zero. -/
@[reassoc]
theorem fullyFaithfulCommaComparison_p0 :
    (fullyFaithfulCommaComparison K f).left ≫ commaP0 K f f =
      (K.cotensor Δ[1] A).intervalEndpoint 0 := by
  change ((commaIdentityIso K A).inv ≫ m) ≫ commaP0 K f f = _
  rw [Category.assoc, commaMap_p0, Category.comp_id, commaIdentityIso_inv_p0]

/-- On the codomain leg, the comparison gives evaluation at one. -/
@[reassoc]
theorem fullyFaithfulCommaComparison_p1 :
    (fullyFaithfulCommaComparison K f).left ≫ commaP1 K f f =
      (K.cotensor Δ[1] A).intervalEndpoint 1 := by
  change ((commaIdentityIso K A).inv ≫ m) ≫ commaP1 K f f = _
  rw [Category.assoc, commaMap_p1, Category.comp_id, commaIdentityIso_inv_p1]

/-- The comparison acts on the interval by actual cotensor postcomposition. -/
@[reassoc]
theorem fullyFaithfulCommaComparison_toInterval :
    (fullyFaithfulCommaComparison K f).left ≫ commaToInterval K f f =
      (K.cotensor Δ[1] A).postcompose (K.cotensor Δ[1] B) f := by
  change ((commaIdentityIso K A).inv ≫ m) ≫ commaToInterval K f f = _
  rw [Category.assoc, commaMap_toInterval, ← commaIdentityIso_hom, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison pulls the comma cell back to the generic arrow whiskered by the functor. -/
theorem fullyFaithfulCommaComparison_cell :
    Arrow.mk (ofHom (fullyFaithfulCommaComparison K f).left ◁ commaCell K f f) =
      Arrow.mk (K.genericArrow A ▷ ofHom f) := by
  change Arrow.mk ((ofHom (commaIdentityIso K A).inv ≫ ofHom m) ◁ commaCell K f f) = _
  calc
    _ = Arrow.mk (ofHom (commaIdentityIso K A).inv ◁ (ofHom m ◁ commaCell K f f)) := by
      simp only [Bicategory.comp_whiskerLeft, Bicategory.Strict.associator_eqToIso,
        eqToIso.hom, eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
    _ = Arrow.mk (ofHom (commaIdentityIso K A).inv ◁ (commaCell K (𝟙 A) (𝟙 A) ▷ ofHom f)) :=
      congrArg (Bicategory.precomp (of B) (ofHom (commaIdentityIso K A).inv)).mapArrow.obj
        (selfCommaMap_whisker K f)
    _ = Arrow.mk ((ofHom (commaIdentityIso K A).inv ◁ commaCell K (𝟙 A) (𝟙 A)) ▷ ofHom f) := by
      simp only [Bicategory.whisker_assoc, Bicategory.Strict.associator_eqToIso,
        eqToIso.hom, eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
    _ = _ :=
      congrArg (Bicategory.postcomp (of ((K.cotensor Δ[1] A).obj)) (ofHom f)).mapArrow.obj
        (commaIdentityIso_cell K A)

private def compEquivalence {L : Type*} [Bicategory L] {a b c : L}
    (e : Bicategory.Equivalence a b) (d : Bicategory.Equivalence b c) :
    Bicategory.Equivalence a c :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (e.unit ≪⊗≫ (e.hom ◁ᵢ d.unit) ▷ᵢ e.inv ≪⊗≫
      Iso.refl ((e.hom ≫ d.hom) ≫ d.inv ≫ e.inv))
    (Iso.refl ((d.inv ≫ e.inv) ≫ e.hom ≫ d.hom) ≪⊗≫
      (d.inv ◁ᵢ e.counit) ▷ᵢ d.hom ≪⊗≫ d.counit)

private def equivalenceOfIso {C : Type*} [Category C] [SimplicialCategory C] {a b : C}
    (e : a ≅ b) : Bicategory.Equivalence (of a) (of b) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso (show 𝟙 (of a) = ofHom e.hom ≫ ofHom e.inv from e.hom_inv_id.symm))
    (eqToIso (show ofHom e.inv ≫ ofHom e.hom = 𝟙 (of b) from e.inv_hom_id))

/-- Absolute right lifting by the identity is equivalent to the specified interval
comparison being the forward arrow of an equivalence in the enriched slice. -/
theorem isAbsKan_identityRightLift_iff_fullyFaithfulCommaComparison :
    Nonempty (RightLift.IsAbsKan (identityRightLift (ofHom f))) ↔
      ∃ e : Bicategory.Equivalence (of (intervalSlice K A)) (of (commaSlice K f f)),
        e.hom = ofHom (fullyFaithfulCommaComparison K f) := by
  rw [show identityRightLift (ofHom f) = RightLift.mk (ofHom (𝟙 A)) (λ_ (ofHom f)).hom from rfl]
  rw [rightLifting_isAbsKan_iff_commaSliceEquivalence_of_realization K f f (𝟙 A)
    (λ_ (ofHom f)).hom (selfCommaMap K f) (selfCommaMap_pastedCell K f)]
  let e := commaIdentitySliceIso K A
  have comparison : fullyFaithfulCommaComparison K f =
      e.inv ≫ rightLiftingCommaSliceHomOfRealization K f f (𝟙 A) (selfCommaMap K f) :=
    MorphismProperty.Over.Hom.ext rfl
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨compEquivalence (equivalenceOfIso e.symm) d, ?_⟩
    change ofHom e.inv ≫ d.hom = _
    rw [hd, comparison]
    rfl
  · rintro ⟨d, hd⟩
    refine ⟨compEquivalence (equivalenceOfIso e) d, ?_⟩
    change ofHom e.hom ≫ d.hom = _
    rw [hd, comparison]
    exact congrArg ofHom (Iso.hom_inv_id_assoc e _)

/-- Riehl–Verity Corollary 3.5.6. Full faithfulness is characterized by the absolute
identity right lift, the absolute identity left lift, postcomposition on every
homotopy category of functor spaces, or the specified comparison over the source square. -/
theorem fullyFaithfulCommaCriterion :
    (Nonempty (RightLift.IsAbsKan (identityRightLift (ofHom f))) ↔
      Nonempty (LeftLift.IsAbsKan (identityLeftLift (ofHom f)))) ∧
    (Nonempty (RightLift.IsAbsKan (identityRightLift (ofHom f))) ↔
      ∀ X : D, Nonempty (hFunPostcomp X f).FullyFaithful) ∧
    (Nonempty (RightLift.IsAbsKan (identityRightLift (ofHom f))) ↔
      ∃ e : Bicategory.Equivalence (of (intervalSlice K A)) (of (commaSlice K f f)),
        e.hom = ofHom (fullyFaithfulCommaComparison K f)) :=
  ⟨isAbsKan_identityRightLift_iff_identityLeftLift (ofHom f),
    (isAbsKan_identityRightLift_iff_fullyFaithful (ofHom f)).trans
      ⟨fun h X ↦ (fullyFaithful_postcomp_iff_hFunPostcomp K f X).1 (h (of X)),
        fun h X ↦ (fullyFaithful_postcomp_iff_hFunPostcomp K f X).2 (h X)⟩,
    isAbsKan_identityRightLift_iff_fullyFaithfulCommaComparison K f⟩

end

end LeanFormalizations.InfinityCosmos
