module

public import RiehlVerity.InfinityCosmos.CommaConstruction

/-!
# Maps between comma ∞-categories

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Example 3.4.4 and the construction in Proposition 3.4.5, pp. 77–78](https://math.jhu.edu/~eriehl/elements.pdf#page=91).
A map of cospans induces a comparison of their chosen comma objects by the
pullback property. On the identity cospan, the map to the interval cotensor
identifies both endpoint projections and the generic arrow, naturally in the
object of the cospan.

The construction uses Mathlib's
[binary product maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L126-L188)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
The [pullback universal property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L105-L127)
and [pullbacks of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L141-L149)
are by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
[Bundling an isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L276-L281)
is by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).

The endpoint calculation uses the
[enriched composition and whiskering formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L59-L99)
by Joël Riou (copyright (c) 2024 Joël Riou), and the
[tensor and unitor laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Category.lean#L353-L356)
from Mathlib's monoidal category development by Michael Jendrusch, Kim Morrison, Bhavik Mehta
and Jakob von Raumer (copyright (c) 2018 Michael Jendrusch).
The comparison of cells uses
[bicategorical precomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L462-L468)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[horizontal composition in a Cat-enriched ordinary category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L261-L326)
by Mario Carneiro and Emily Riehl (copyright (c) 2025 Mario Carneiro),
[arrow extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L148)
and [the functor on arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L359)
by Markus Himmel (copyright (c) 2020 Markus Himmel), and
[transport by equalities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L101-L126)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits MonoidalCategory SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
variable (K : InfinityCosmos D) {A B C A' B' C' : D}

/-- Postcomposition of the unit cotensor is the given map. -/
theorem unit_postcompose (p : A ⟶ A') :
    (SimplicialCotensor.unit A).postcompose (SimplicialCotensor.unit A') p = p := by
  apply ((SimplicialCotensor.unit A').homEquiv (SimplicialCotensor.unit A).obj).injective
  rw [SimplicialCotensor.postcompose, Equiv.apply_symm_apply]
  refine Eq.trans ?_ ((SimplicialCotensor.unit A').homEquiv_apply p).symm
  change eId SSet.{v} A ≫ eHomWhiskerLeft SSet.{v} A p =
    eId SSet.{v} A' ≫ eHomWhiskerRight SSet.{v} p A'
  calc
    _ = eHomEquiv SSet.{v} (𝟙 A ≫ p) := by
      rw [eHomWhiskerLeft, eHomEquiv_comp, unitors_inv_equal,
        rightUnitor_inv_comp_tensorHom_assoc, eHomEquiv_id]
    _ = eHomEquiv SSet.{v} (p ≫ 𝟙 A') := by rw [Category.id_comp, Category.comp_id]
    _ = _ := by
      rw [eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_comp_tensorHom_assoc, eHomEquiv_id]

/-- Postcomposition of the interval cotensor commutes with evaluation at each vertex. -/
@[reassoc]
theorem intervalEndpoint_postcompose (p : A ⟶ A') (i : Fin 2) :
    (K.cotensor Δ[1] A).postcompose (K.cotensor Δ[1] A') p ≫
      (K.cotensor Δ[1] A').intervalEndpoint i =
        (K.cotensor Δ[1] A).intervalEndpoint i ≫ p := by
  let vertex := SSet.const (X := 𝟙_ SSet.{v}) (stdSimplex.obj₀Equiv.symm i)
  change _ ≫ (K.cotensor Δ[1] A').restrict (SimplicialCotensor.unit A') vertex =
    (K.cotensor Δ[1] A).restrict (SimplicialCotensor.unit A) vertex ≫ _
  rw [← SimplicialCotensor.restrict_postcompose, unit_postcompose]

/-- The ordered endpoint pair is natural in the object of the interval cotensor. -/
@[reassoc]
theorem intervalEndpointPair_postcompose (p : A ⟶ A') :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1)
      ((K.cotensor Δ[1] A).intervalEndpoint 0) ≫ prod.map p p =
        (K.cotensor Δ[1] A).postcompose (K.cotensor Δ[1] A') p ≫
          prod.lift ((K.cotensor Δ[1] A').intervalEndpoint 1)
            ((K.cotensor Δ[1] A').intervalEndpoint 0) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, prod.lift_fst, prod.lift_fst_assoc,
      intervalEndpoint_postcompose]
  · simp only [Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc,
      intervalEndpoint_postcompose]

variable (f : B ⟶ A) (g : C ⟶ A) (f' : B' ⟶ A') (g' : C' ⟶ A')
variable (r : C ⟶ C') (p : A ⟶ A') (q : B ⟶ B')
variable (hg : g ≫ p = r ≫ g') (hf : f ≫ p = q ≫ f')

include hg hf

/-- A map of cospans induces a commuting square on their ordered products. -/
@[reassoc]
theorem commaBaseMap_naturality :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    prod.map g f ≫ prod.map p p = prod.map r q ≫ prod.map g' f' := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  change prod.map g f ≫ prod.map p p = prod.map r q ≫ prod.map g' f'
  rw [prod.map_map, prod.map_map, hg, hf]

/-- The comparison of comma ∞-categories induced by a map of cospans. -/
def commaMap : comma K f g ⟶ comma K f' g' := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  refine (comma_isPullback K f' g').lift (commaProjection K f g ≫ prod.map r q)
    (commaToInterval K f g ≫ (K.cotensor Δ[1] A).postcompose (K.cotensor Δ[1] A') p) ?_
  rw [Category.assoc, ← commaBaseMap_naturality K f g f' g' r p q hg hf,
    ← Category.assoc, (comma_isPullback K f g).w, Category.assoc,
    intervalEndpointPair_postcompose, ← Category.assoc]

/-- On the base product, the comma comparison acts by the ordered product of the verticals. -/
@[reassoc]
theorem commaMap_projection :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    commaMap K f g f' g' r p q hg hf ≫ commaProjection K f' g' =
      commaProjection K f g ≫ prod.map r q := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  exact IsPullback.lift_fst (comma_isPullback K f' g') _ _ _

/-- On the interval cotensor, the comma comparison acts by postcomposition. -/
@[reassoc]
theorem commaMap_toInterval :
    commaMap K f g f' g' r p q hg hf ≫ commaToInterval K f' g' =
      commaToInterval K f g ≫ (K.cotensor Δ[1] A).postcompose (K.cotensor Δ[1] A') p :=
  IsPullback.lift_snd (comma_isPullback K f' g') _ _ _

/-- On the domain leg, the comma comparison acts by the domain vertical. -/
@[reassoc]
theorem commaMap_p0 :
    commaMap K f g f' g' r p q hg hf ≫ commaP0 K f' g' = commaP0 K f g ≫ q := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  have h := commaMap_projection_assoc K f g f' g' r p q hg hf
    (prod.snd : C' ⨯ B' ⟶ B')
  simpa only [Category.assoc, prod.map_snd, commaProjection_eq_prod_lift,
    prod.lift_snd, prod.lift_snd_assoc] using h

/-- On the codomain leg, the comma comparison acts by the codomain vertical. -/
@[reassoc]
theorem commaMap_p1 :
    commaMap K f g f' g' r p q hg hf ≫ commaP1 K f' g' = commaP1 K f g ≫ r := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  have h := commaMap_projection_assoc K f g f' g' r p q hg hf
    (prod.fst : C' ⨯ B' ⟶ C')
  simpa only [Category.assoc, prod.map_fst, commaProjection_eq_prod_lift,
    prod.lift_fst, prod.lift_fst_assoc] using h

omit hg hf in
/-- The comma comparison of the identity map of a cospan is the identity. -/
@[simp]
theorem commaMap_id :
    commaMap K f g f g (𝟙 C) (𝟙 A) (𝟙 B) (by simp) (by simp) = 𝟙 (comma K f g) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  apply (comma_isPullback K f g).hom_ext
  · simp only [commaMap_projection, prod.map_id_id, Category.comp_id, Category.id_comp]
  · simp only [commaMap_toInterval, SimplicialCotensor.postcompose_id, Category.comp_id,
      Category.id_comp]

/-- The comparison of a composite of cospan maps is the composite of their comparisons. -/
theorem commaMap_comp {A'' B'' C'' : D} (f'' : B'' ⟶ A'') (g'' : C'' ⟶ A'')
    (r' : C' ⟶ C'') (p' : A' ⟶ A'') (q' : B' ⟶ B'')
    (hg' : g' ≫ p' = r' ≫ g'') (hf' : f' ≫ p' = q' ≫ f'') :
    commaMap K f g f'' g'' (r ≫ r') (p ≫ p') (q ≫ q')
        (by rw [← Category.assoc, hg, Category.assoc, hg', Category.assoc])
        (by rw [← Category.assoc, hf, Category.assoc, hf', Category.assoc]) =
      commaMap K f g f' g' r p q hg hf ≫ commaMap K f' g' f'' g'' r' p' q' hg' hf' := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  apply (comma_isPullback K f'' g'').hom_ext
  · rw [commaMap_projection, Category.assoc, commaMap_projection, commaMap_projection_assoc,
      prod.map_map]
  · rw [commaMap_toInterval, Category.assoc, commaMap_toInterval, commaMap_toInterval_assoc,
      SimplicialCotensor.postcompose_comp]

omit hg hf

variable (A)

/-- For the identity cospan, the comparison to the interval cotensor is an isomorphism.
This is Riehl–Verity's Example 3.4.4. -/
def commaIdentityIso : comma K (𝟙 A) (𝟙 A) ≅ (K.cotensor Δ[1] A).obj := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let : IsIso (prod.map (𝟙 A) (𝟙 A) : A ⨯ A ⟶ A ⨯ A) := by
    rw [prod.map_id_id]
    infer_instance
  let := (comma_isPullback K (𝟙 A) (𝟙 A)).isIso_snd_of_isIso
  exact asIso (commaToInterval K (𝟙 A) (𝟙 A))

/-- The forward map of the identity-cospan isomorphism is the chosen map to the cotensor. -/
@[simp]
theorem commaIdentityIso_hom :
    (commaIdentityIso K A).hom = commaToInterval K (𝟙 A) (𝟙 A) := by rfl

/-- The identity-cospan isomorphism identifies the domain projection with endpoint zero. -/
@[reassoc]
theorem commaIdentityIso_hom_endpoint_zero :
    (commaIdentityIso K A).hom ≫ (K.cotensor Δ[1] A).intervalEndpoint 0 =
      commaP0 K (𝟙 A) (𝟙 A) := by
  simp only [commaIdentityIso_hom, commaToInterval_endpoint_zero, Category.comp_id]

/-- The identity-cospan isomorphism identifies the codomain projection with endpoint one. -/
@[reassoc]
theorem commaIdentityIso_hom_endpoint_one :
    (commaIdentityIso K A).hom ≫ (K.cotensor Δ[1] A).intervalEndpoint 1 =
      commaP1 K (𝟙 A) (𝟙 A) := by
  simp only [commaIdentityIso_hom, commaToInterval_endpoint_one, Category.comp_id]

/-- Transporting the domain projection to the interval cotensor gives endpoint zero. -/
@[reassoc]
theorem commaIdentityIso_inv_p0 :
    (commaIdentityIso K A).inv ≫ commaP0 K (𝟙 A) (𝟙 A) =
      (K.cotensor Δ[1] A).intervalEndpoint 0 := by
  rw [← commaIdentityIso_hom_endpoint_zero, Iso.inv_hom_id_assoc]

/-- Transporting the codomain projection to the interval cotensor gives endpoint one. -/
@[reassoc]
theorem commaIdentityIso_inv_p1 :
    (commaIdentityIso K A).inv ≫ commaP1 K (𝟙 A) (𝟙 A) =
      (K.cotensor Δ[1] A).intervalEndpoint 1 := by
  rw [← commaIdentityIso_hom_endpoint_one, Iso.inv_hom_id_assoc]

/-- The forward map of the identity-cospan isomorphism carries the generic arrow
to the comma cell by whiskering. -/
theorem commaIdentityIso_whiskerLeft_genericArrow :
    Arrow.mk (commaCell K (𝟙 A) (𝟙 A)) =
      Arrow.mk (ofHom (commaIdentityIso K A).hom ◁ K.genericArrow A) :=
  commaCell_eq_whiskerLeft_genericArrow K (𝟙 A) (𝟙 A)

/-- Transporting the identity-cospan cell to the interval cotensor gives the generic arrow. -/
theorem commaIdentityIso_cell :
    Arrow.mk (ofHom (commaIdentityIso K A).inv ◁ commaCell K (𝟙 A) (𝟙 A)) =
      Arrow.mk (K.genericArrow A) := by
  have h := congrArg (Bicategory.precomp (of A) (ofHom (commaIdentityIso K A).inv)).mapArrow.obj
    (commaIdentityIso_whiskerLeft_genericArrow K A)
  change Arrow.mk (ofHom (commaIdentityIso K A).inv ◁ commaCell K (𝟙 A) (𝟙 A)) =
    Arrow.mk (ofHom (commaIdentityIso K A).inv ◁
      (ofHom (commaIdentityIso K A).hom ◁ K.genericArrow A)) at h
  rw [h]
  let i := commaIdentityIso K A
  have hinv : ofHom i.inv ≫ ofHom i.hom = 𝟙 (of (K.cotensor Δ[1] A).obj) := i.inv_hom_id
  have hassoc := (CatEnrichedOrdinary.hComp_assoc_heq (𝟙 (ofHom i.inv)) (𝟙 (ofHom i.hom))
    (K.genericArrow A)).symm
  rw [CatEnrichedOrdinary.id_hComp_id, hinv] at hassoc
  have hcell := hassoc.trans (CatEnrichedOrdinary.id_hComp_heq (K.genericArrow A))
  refine Arrow.ext ?_ ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ofHom ((K.cotensor Δ[1] A).intervalEndpoint 0)) hinv).trans
        (Category.id_comp _))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ofHom ((K.cotensor Δ[1] A).intervalEndpoint 1)) hinv).trans
        (Category.id_comp _))
  · simp only [Arrow.mk_hom, ← heq_eq_eq, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    exact hcell

/-- The identification of the identity comma object with the interval cotensor is natural. -/
@[reassoc]
theorem commaIdentityIso_naturality (p : A ⟶ A') :
    commaMap K (𝟙 A) (𝟙 A) (𝟙 A') (𝟙 A') p p p (by simp) (by simp) ≫
      (commaIdentityIso K A').hom =
        (commaIdentityIso K A).hom ≫
          (K.cotensor Δ[1] A).postcompose (K.cotensor Δ[1] A') p := by
  simp only [commaIdentityIso_hom, commaMap_toInterval]

end

end LeanFormalizations.InfinityCosmos
