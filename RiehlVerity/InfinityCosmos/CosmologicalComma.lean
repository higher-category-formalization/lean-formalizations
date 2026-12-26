module

public import RiehlVerity.InfinityCosmos.CommaConstruction
public import RiehlVerity.InfinityCosmos.CosmologicalGenericArrow

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Cosmological functors preserve comma objects

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Corollary 3.5.7, proof, p. 86](https://math.jhu.edu/~eriehl/elements.pdf#page=100).
A cosmological functor, in the sense of [Definition 1.3.1](https://math.jhu.edu/~eriehl/elements.pdf#page=42),
preserves the [pullback (3.4.2)](https://math.jhu.edu/~eriehl/elements.pdf#page=90) that
defines the comma object. The product and cotensor comparisons identify the image square
with the chosen target cospan. The image of the comma 2-cell then agrees with the target
comma 2-cell along the comparison, by preservation of the
[generic arrow (3.2.3)](https://math.jhu.edu/~eriehl/elements.pdf#page=82).

We use Mathlib's
[discrete equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Discrete/Basic.lean#L284-L291)
by Stephen Morgan, Kim Morrison and Floris van Doorn (copyright (c) 2017 Kim Morrison),
[transport of limit preservation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean#L266-L276)
by Kim Morrison, Reid Barton, Bhavik Mehta and Jakob von Raumer (copyright (c) 2018 Kim Morrison),
and [binary product comparison isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Preserves/Shapes/BinaryProducts.lean#L86-L96)
by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta). The
[comparison projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/ProdComparison.lean#L46-L58)
and [binary product maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L55-L156)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
[Mapping a pullback square](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L794-L804),
[transporting it along isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L80-L100)
and [comparing two pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L162-L176)
are by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).

[Composite whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L83-L87),
[precomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L463-L468)
and [the strict associator](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L49-L54)
are by Yuma Mizuno (copyright (c) 2021 and 2022 Yuma Mizuno). The
[strict pseudofunctor laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/StrictPseudofunctor.lean#L42-L64)
are by Calle Sönne (copyright (c) 2025 Calle Sönne). The
[transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160)
and [action on arrow categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L354)
are by Markus Himmel (copyright (c) 2020 Markus Himmel).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory CategoryTheory.Limits SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u w

namespace LeanFormalizations.CosmologicalFunctor

open InfinityCosmos HomotopyTwoCategory

noncomputable section

variable {E : Type u} {D : Type w} [Category.{v} E] [Category.{v} D]
  [SimplicialCategory E] [SimplicialCategory D]
variable {K : InfinityCosmos E} {L : InfinityCosmos D} (F : CosmologicalFunctor K L)

local notation "G" => underlyingFunctor F.enriched
local notation "H" => F.homotopyTwoFunctor

private theorem preservesBinaryProducts : PreservesLimitsOfShape (Discrete WalkingPair) G := by
  let := F.preservesProducts (ULift.{v} WalkingPair)
  exact preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{v}) G

/-- The ordinary binary product comparison for the products supplied by the two cosmoi. -/
def binaryProductIso (X Y : E) :
    let : HasBinaryProducts E := SimplicialBinaryProduct.hasBinaryProducts K
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
    (G).obj (X ⨯ Y) ≅ (G).obj X ⨯ (G).obj Y := by
  let : HasBinaryProducts E := SimplicialBinaryProduct.hasBinaryProducts K
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
  let := preservesBinaryProducts F
  exact PreservesLimitPair.iso G X Y

/-- The product comparison recovers the image of the first projection. -/
@[reassoc]
theorem binaryProductIso_hom_fst (X Y : E) :
    let : HasBinaryProducts E := SimplicialBinaryProduct.hasBinaryProducts K
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
    (F.binaryProductIso X Y).hom ≫ prod.fst = (G).map (prod.fst : X ⨯ Y ⟶ X) := by
  let : HasBinaryProducts E := SimplicialBinaryProduct.hasBinaryProducts K
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
  let := preservesBinaryProducts F
  change (PreservesLimitPair.iso G X Y).hom ≫ prod.fst = _
  rw [PreservesLimitPair.iso_hom, prodComparison_fst]

/-- The product comparison recovers the image of the second projection. -/
@[reassoc]
theorem binaryProductIso_hom_snd (X Y : E) :
    let : HasBinaryProducts E := SimplicialBinaryProduct.hasBinaryProducts K
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
    (F.binaryProductIso X Y).hom ≫ prod.snd = (G).map (prod.snd : X ⨯ Y ⟶ Y) := by
  let : HasBinaryProducts E := SimplicialBinaryProduct.hasBinaryProducts K
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
  let := preservesBinaryProducts F
  change (PreservesLimitPair.iso G X Y).hom ≫ prod.snd = _
  rw [PreservesLimitPair.iso_hom, prodComparison_snd]

variable {A B C : E} (f : B ⟶ A) (g : C ⟶ A)

set_option backward.isDefEq.respectTransparency false in
private theorem map_comma_isPullback :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
    IsPullback ((G).map (K.commaProjection f g) ≫ (F.binaryProductIso C B).hom)
      ((G).map (K.commaToInterval f g) ≫ (F.cotensorIso Δ[1] A).hom)
      (prod.map ((G).map g) ((G).map f))
      (prod.lift ((L.cotensor Δ[1] ((G).obj A)).intervalEndpoint 1)
        ((L.cotensor Δ[1] ((G).obj A)).intervalEndpoint 0)) := by
  let : HasBinaryProducts E := SimplicialBinaryProduct.hasBinaryProducts K
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
  let p := prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1)
    ((K.cotensor Δ[1] A).intervalEndpoint 0)
  let : PreservesLimit (cospan p (prod.map g f)) G :=
    F.preservesPullback p (prod.map g f) (K.isofibration_intervalEndpointPair_of_cosmos A)
  have h := ((G).map_isPullback (K.comma_isPullback f g).flip).flip
  refine h.of_iso (Iso.refl _) (F.binaryProductIso C B) (F.cotensorIso Δ[1] A)
    (F.binaryProductIso A A) (Category.id_comp _).symm (Category.id_comp _).symm ?_ ?_
  · apply prod.hom_ext
    · simp only [Category.assoc, F.binaryProductIso_hom_fst, prod.map_fst,
        F.binaryProductIso_hom_fst_assoc, ← Functor.map_comp]
    · simp only [Category.assoc, F.binaryProductIso_hom_snd, prod.map_snd,
        F.binaryProductIso_hom_snd_assoc, ← Functor.map_comp]
  · apply prod.hom_ext
    · rw [Category.assoc, F.binaryProductIso_hom_fst, ← Functor.map_comp, prod.lift_fst,
        Category.assoc, prod.lift_fst]
      exact (F.cotensorIso_hom_intervalEndpoint A 1).symm
    · rw [Category.assoc, F.binaryProductIso_hom_snd, ← Functor.map_comp, prod.lift_snd,
        Category.assoc, prod.lift_snd]
      exact (F.cotensorIso_hom_intervalEndpoint A 0).symm

/-- The canonical isomorphism from the image comma object to the comma object of the image cospan. -/
def commaIso : (G).obj (K.comma f g) ≅ L.comma ((G).map f) ((G).map g) :=
  (map_comma_isPullback F f g).isoIsPullback _ _ (L.comma_isPullback ((G).map f) ((G).map g))

/-- The comma comparison commutes with projection to the base along the product comparison. -/
@[reassoc]
theorem commaIso_hom_commaProjection :
    (F.commaIso f g).hom ≫ L.commaProjection ((G).map f) ((G).map g) =
      (G).map (K.commaProjection f g) ≫ (F.binaryProductIso C B).hom :=
  (map_comma_isPullback F f g).isoIsPullback_hom_fst _ _ (L.comma_isPullback ((G).map f) ((G).map g))

/-- The comma comparison commutes with projection to the interval along the cotensor comparison. -/
@[reassoc]
theorem commaIso_hom_commaToInterval :
    (F.commaIso f g).hom ≫ L.commaToInterval ((G).map f) ((G).map g) =
      (G).map (K.commaToInterval f g) ≫ (F.cotensorIso Δ[1] A).hom :=
  (map_comma_isPullback F f g).isoIsPullback_hom_snd _ _ (L.comma_isPullback ((G).map f) ((G).map g))

/-- The comma comparison commutes with the domain projection. -/
@[reassoc]
theorem commaIso_hom_commaP0 :
    (F.commaIso f g).hom ≫ L.commaP0 ((G).map f) ((G).map g) = (G).map (K.commaP0 f g) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
  have h := congrArg (fun k ↦ k ≫ (prod.snd : (G).obj C ⨯ (G).obj B ⟶ (G).obj B))
    (F.commaIso_hom_commaProjection f g)
  simpa only [Category.assoc, F.binaryProductIso_hom_snd, ← Functor.map_comp,
    K.commaProjection_eq_prod_lift, L.commaProjection_eq_prod_lift, prod.lift_snd] using h

/-- The comma comparison commutes with the codomain projection. -/
@[reassoc]
theorem commaIso_hom_commaP1 :
    (F.commaIso f g).hom ≫ L.commaP1 ((G).map f) ((G).map g) = (G).map (K.commaP1 f g) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts L
  have h := congrArg (fun k ↦ k ≫ (prod.fst : (G).obj C ⨯ (G).obj B ⟶ (G).obj C))
    (F.commaIso_hom_commaProjection f g)
  simpa only [Category.assoc, F.binaryProductIso_hom_fst, ← Functor.map_comp,
    K.commaProjection_eq_prod_lift, L.commaProjection_eq_prod_lift, prod.lift_fst] using h

set_option backward.isDefEq.respectTransparency false in
private theorem map_whiskerLeft_genericArrow {X : E} (x : X ⟶ (K.cotensor Δ[1] A).obj) :
    Arrow.mk ((H).map₂ (ofHom x ◁ K.genericArrow A)) =
      Arrow.mk (ofHom ((G).map x ≫ (F.cotensorIso Δ[1] A).hom) ◁ L.genericArrow ((G).obj A)) := by
  simp only [(H).map₂_whisker_left, (H).mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  refine (congrArg (Bicategory.precomp (of ((G).obj A)) ((H).map (ofHom x))).mapArrow.obj
    (F.map_genericArrow A)).trans ?_
  change Arrow.mk (ofHom ((G).map x) ◁
      (ofHom (F.cotensorIso Δ[1] A).hom ◁ L.genericArrow ((G).obj A))) =
    Arrow.mk ((ofHom ((G).map x) ≫ ofHom (F.cotensorIso Δ[1] A).hom) ◁ L.genericArrow ((G).obj A))
  simp only [Bicategory.comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

set_option backward.isDefEq.respectTransparency false in
/-- The image comma 2-cell is the target comma 2-cell whiskered by the comparison.
Equality in the arrow category includes transport of both endpoints. -/
theorem map_commaCell :
    Arrow.mk ((H).map₂ (K.commaCell f g)) =
      Arrow.mk (ofHom (F.commaIso f g).hom ◁ L.commaCell ((G).map f) ((G).map g)) := by
  calc
    Arrow.mk ((H).map₂ (K.commaCell f g)) = Arrow.mk ((H).map₂ (ofHom (K.commaToInterval f g) ◁ K.genericArrow A)) :=
      congrArg ((H).mapFunctor (of (K.comma f g)) (of A)).mapArrow.obj
        (K.commaCell_eq_whiskerLeft_genericArrow f g)
    _ = Arrow.mk (ofHom ((G).map (K.commaToInterval f g) ≫ (F.cotensorIso Δ[1] A).hom) ◁
          L.genericArrow ((G).obj A)) :=
      map_whiskerLeft_genericArrow F (K.commaToInterval f g)
    _ = Arrow.mk (ofHom (F.commaIso f g).hom ◁
          (ofHom (L.commaToInterval ((G).map f) ((G).map g)) ◁ L.genericArrow ((G).obj A))) := by
      rw [← F.commaIso_hom_commaToInterval]
      change Arrow.mk ((ofHom (F.commaIso f g).hom ≫
        ofHom (L.commaToInterval ((G).map f) ((G).map g))) ◁ L.genericArrow ((G).obj A)) = _
      simp only [Bicategory.comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
        eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
    _ = _ :=
      congrArg (Bicategory.precomp (of ((G).obj A)) (ofHom (F.commaIso f g).hom)).mapArrow.obj
        (L.commaCell_eq_whiskerLeft_genericArrow ((G).map f) ((G).map g)).symm

end

end LeanFormalizations.CosmologicalFunctor
