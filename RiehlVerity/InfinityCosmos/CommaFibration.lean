module

public import RiehlVerity.InfinityCosmos.CommaEquivalence

import all RiehlVerity.InfinityCosmos.ArrowEndpointPair
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Isofibrations of comma ∞-categories

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.4.5, pp. 77–78](https://math.jhu.edu/~eriehl/elements.pdf#page=91)
and [Exercise 3.4.i, p. 81](https://math.jhu.edu/~eriehl/elements.pdf#page=95).
The map of comma ∞-categories factors through the comma of the two legs postcomposed
by the central vertical. The first factor is a pullback of the Leibniz cotensor along
`∂Δ[1] ↪ Δ[1]` and the second factor is a pullback of the product of the outside
verticals. This gives preservation of isofibrations and of trivial fibrations in
the sense of [Definition 1.2.2](https://math.jhu.edu/~eriehl/elements.pdf#page=29).

The proof uses Mathlib's
[binary product maps and projection formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L77-L188)
and [symmetry of binary products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L273-L293)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
[Pullback cancellation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L219-L233),
[base change along a product projection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L329-L350),
[the pullback criterion by existence and uniqueness of lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L362-L378)
and [the pullback universal property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L105-L127)
are by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
[Chosen pullbacks and their projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L85-L131)
and [their universal property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L171-L225)
are by Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl and Calle Sönne
(copyright (c) 2018 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
variable (K : InfinityCosmos D) {A B C A' B' C' : D}
variable (f : B ⟶ A) (g : C ⟶ A) (f' : B' ⟶ A') (g' : C' ⟶ A')
variable (r : C ⟶ C') (p : A ⟶ A') (q : B ⟶ B')
variable (hg : g ≫ p = r ≫ g') (hf : f ≫ p = q ≫ f')

/-- The comma comparison that postcomposes both legs by the central vertical. -/
def commaMapPostcompose : comma K f g ⟶ comma K (f ≫ p) (g ≫ p) :=
  commaMap K f g (f ≫ p) (g ≫ p) (𝟙 C) p (𝟙 B) (by simp) (by simp)

/-- The comma comparison that changes the outside objects of the postcomposed cospan. -/
def commaMapBaseChange : comma K (f ≫ p) (g ≫ p) ⟶ comma K f' g' :=
  commaMap K (f ≫ p) (g ≫ p) f' g' r (𝟙 A') q
    (by simpa only [Category.comp_id] using hg) (by simpa only [Category.comp_id] using hf)

/-- The actual comma comparison is the composite of postcomposition and base change. -/
theorem commaMap_factorization :
    commaMap K f g f' g' r p q hg hf =
      commaMapPostcompose K f g p ≫ commaMapBaseChange K f g f' g' r p q hg hf := by
  simpa only [commaMapPostcompose, commaMapBaseChange, Category.id_comp, Category.comp_id] using
    commaMap_comp K f g (f ≫ p) (g ≫ p) (𝟙 C) p (𝟙 B) (by simp) (by simp)
      f' g' r (𝟙 A') q (by simpa only [Category.comp_id] using hg)
      (by simpa only [Category.comp_id] using hf)

/-- The base change factor is the pullback of the ordered product of the outside verticals. -/
theorem commaMapBaseChange_isPullback :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    IsPullback (commaProjection K (f ≫ p) (g ≫ p))
      (commaMapBaseChange K f g f' g' r p q hg hf) (prod.map r q)
      (commaProjection K f' g') := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  refine (IsPullback.of_right ?_ ?_ (comma_isPullback K f' g').flip).flip
  · rw [commaMapBaseChange, commaMap_toInterval, SimplicialCotensor.postcompose_id,
      Category.comp_id, prod.map_map, ← hg, ← hf]
    exact (comma_isPullback K (f ≫ p) (g ≫ p)).flip
  · rw [commaMapBaseChange, commaMap_projection]

/-- The ordered boundary cotensor comparison is natural in the object being cotensored. -/
theorem boundaryCotensorIsoProd_naturality [HasBinaryProducts D] :
    (K.cotensor ∂Δ[1] A).postcompose (K.cotensor ∂Δ[1] A') p ≫
        (K.boundaryCotensorIsoProd A').hom =
      (K.boundaryCotensorIsoProd A).hom ≫ prod.map p p := by
  have endpoint (i : Fin 2) :
      (K.cotensor ∂Δ[1] A).postcompose (K.cotensor ∂Δ[1] A') p ≫ K.boundaryEndpoint A' i =
        K.boundaryEndpoint A i ≫ p := by
    let vertex := SSet.const (X := 𝟙_ SSet.{v}) (boundaryVertex i)
    change _ ≫ (K.cotensor ∂Δ[1] A').restrict (SimplicialCotensor.unit A') vertex =
      (K.cotensor ∂Δ[1] A).restrict (SimplicialCotensor.unit A) vertex ≫ _
    rw [← SimplicialCotensor.restrict_postcompose, unit_postcompose]
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, boundaryCotensorIsoProd_hom_fst,
      boundaryCotensorIsoProd_hom_fst_assoc, endpoint]
  · simp only [Category.assoc, prod.map_snd, boundaryCotensorIsoProd_hom_snd,
      boundaryCotensorIsoProd_hom_snd_assoc, endpoint]

variable (hp : K.isofibrations p)

local notation "boundaryPostcompose" =>
  SimplicialCotensor.postcompose (K.cotensor ∂Δ[1] A) (K.cotensor ∂Δ[1] A') p
local notation "boundaryRestrictTarget" =>
  SimplicialCotensor.restrict (K.cotensor Δ[1] A') (K.cotensor ∂Δ[1] A') (Subcomplex.ι (boundary 1))
local notation "intervalPostcompose" =>
  SimplicialCotensor.postcompose (K.cotensor Δ[1] A) (K.cotensor Δ[1] A') p

/-- The chosen pullback target of the Leibniz cotensor of the interval boundary inclusion with
the central isofibration. -/
abbrev boundaryLeibnizTarget : D :=
  letI := (K.leibnizPullback (boundary 1).ι p hp).toHasLimit
  Limits.pullback boundaryPostcompose boundaryRestrictTarget

/-- The Leibniz cotensor of the interval boundary inclusion with the central isofibration. -/
abbrev boundaryLeibnizMap : (K.cotensor Δ[1] A).obj ⟶ boundaryLeibnizTarget K p hp :=
  let := (K.leibnizPullback (boundary 1).ι p hp).toHasLimit
  (K.cotensor Δ[1] A).leibnizMap (K.cotensor ∂Δ[1] A) (K.cotensor Δ[1] A')
    (K.cotensor ∂Δ[1] A') (boundary 1).ι p

/-- The map from the middle comma to the Leibniz target. Its boundary component is the pair
of original endpoints in `A` and its interval component is the arrow in `A'`. -/
@[expose] def commaToBoundaryLeibniz :
    comma K (f ≫ p) (g ≫ p) ⟶ boundaryLeibnizTarget K p hp := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let := (K.leibnizPullback (boundary 1).ι p hp).toHasLimit
  refine pullback.lift (commaProjection K (f ≫ p) (g ≫ p) ≫ prod.map g f ≫
    (K.boundaryCotensorIsoProd A).inv) (commaToInterval K (f ≫ p) (g ≫ p)) ?_
  rw [← cancel_mono (K.boundaryCotensorIsoProd A').hom]
  simp only [Category.assoc, boundaryCotensorIsoProd_naturality, Iso.inv_hom_id_assoc,
    K.restrict_boundaryCotensorIsoProd_hom]
  rw [prod.map_map]
  exact (comma_isPullback K (f ≫ p) (g ≫ p)).w

/-- The postcomposition factor is a pullback of the actual Leibniz cotensor of the
interval boundary inclusion with the central isofibration. -/
theorem commaMapPostcompose_isPullback :
    IsPullback (commaToInterval K f g) (commaMapPostcompose K f g p) (boundaryLeibnizMap K p hp)
      (commaToBoundaryLeibniz K f g p hp) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let := (K.leibnizPullback (boundary 1).ι p hp).toHasLimit
  have projection : commaMapPostcompose K f g p ≫ commaProjection K (f ≫ p) (g ≫ p) =
      commaProjection K f g := by
    simp only [commaMapPostcompose, commaMap_projection, prod.map_id_id, Category.comp_id]
  have interval : commaMapPostcompose K f g p ≫ commaToInterval K (f ≫ p) (g ≫ p) =
      commaToInterval K f g ≫ intervalPostcompose :=
    commaMap_toInterval ..
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp only [Category.assoc, boundaryLeibnizMap, SimplicialCotensor.leibnizMap,
        pullback.lift_fst, commaToBoundaryLeibniz]
      rw [← Category.assoc (commaMapPostcompose K f g p), projection,
        ← cancel_mono (K.boundaryCotensorIsoProd A).hom, Category.assoc,
        K.restrict_boundaryCotensorIsoProd_hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      exact (comma_isPullback K f g).w.symm
    · simpa only [Category.assoc, boundaryLeibnizMap, SimplicialCotensor.leibnizMap,
        pullback.lift_snd, commaToBoundaryLeibniz] using interval.symm
  · intro X a b interval_eq middle_eq
    apply (comma_isPullback K f g).hom_ext
    · have h := congrArg (· ≫ commaProjection K (f ≫ p) (g ≫ p)) middle_eq
      simpa only [Category.assoc, projection] using h
    · exact interval_eq
  · intro X a b w
    -- The boundary component allows the lift into the original comma.
    have boundary_eq := congrArg (· ≫ pullback.fst boundaryPostcompose boundaryRestrictTarget ≫
      (K.boundaryCotensorIsoProd A).hom) w
    simp only [Category.assoc, boundaryLeibnizMap, SimplicialCotensor.leibnizMap,
      pullback.lift_fst_assoc, commaToBoundaryLeibniz, Iso.inv_hom_id, Category.comp_id,
      K.restrict_boundaryCotensorIsoProd_hom] at boundary_eq
    have interval_eq := congrArg (· ≫ pullback.snd boundaryPostcompose boundaryRestrictTarget) w
    simp only [Category.assoc, boundaryLeibnizMap, SimplicialCotensor.leibnizMap,
      pullback.lift_snd, commaToBoundaryLeibniz] at interval_eq
    refine ⟨(comma_isPullback K f g).lift (b ≫ commaProjection K (f ≫ p) (g ≫ p)) a
      (by simpa only [Category.assoc] using boundary_eq.symm),
      IsPullback.lift_snd .., ?_⟩
    -- The interval component identifies the resulting map to the middle comma.
    apply (comma_isPullback K (f ≫ p) (g ≫ p)).hom_ext
    · rw [Category.assoc, projection, IsPullback.lift_fst]
    · rw [Category.assoc, interval, IsPullback.lift_snd_assoc, interval_eq]

/-- The binary product of two isofibrations is an isofibration. -/
theorem isofibration_prodMap [HasBinaryProducts D] {r : C ⟶ C'} {q : B ⟶ B'}
    (hr : K.isofibrations r) (hq : K.isofibrations q) : K.isofibrations (prod.map r q) := by
  have left := K.isofibration_of_isPullback (IsPullback.of_prod_fst_with_id r B) hr
  have right := K.isofibration_of_isPullback (IsPullback.of_prod_fst_with_id q C') hq
  have swap :
      (prod.braiding C' B).hom ≫ prod.map q (𝟙 C') ≫ (prod.braiding B' C').hom =
        prod.map (𝟙 C') q := by
    rw [braid_natural, ← Category.assoc, prod.symmetry, Category.id_comp]
  rw [← show prod.map r (𝟙 B) ≫ prod.map (𝟙 C') q = prod.map r q by
    rw [prod.map_map, Category.comp_id, Category.id_comp], ← swap]
  exact K.isofibration_comp left (K.isofibration_comp
    (K.isofibration_of_isIso _) (K.isofibration_comp right (K.isofibration_of_isIso _)))

/-- A map of cospans whose verticals are isofibrations induces an isofibration of commas
(Elements, Proposition 3.4.5). -/
theorem isofibration_commaMap (hr : K.isofibrations r) (hp : K.isofibrations p)
    (hq : K.isofibrations q) :
    K.isofibrations (commaMap K f g f' g' r p q hg hf) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  rw [commaMap_factorization]
  exact K.isofibration_comp
    (K.isofibration_of_isPullback (commaMapPostcompose_isPullback K f g p hp)
      (K.isofibration_leibnizMap (boundary 1).ι p hp))
    (K.isofibration_of_isPullback (commaMapBaseChange_isPullback K f g f' g' r p q hg hf)
      (isofibration_prodMap K hr hq))

/-- A map of cospans whose verticals are trivial fibrations induces a trivial fibration of
commas (Elements, Proposition 3.4.5). A trivial fibration is an isofibration and a
representable equivalence. -/
theorem trivialFibration_commaMap
    (hr : K.isofibrations r ∧ IsRepresentableEquivalence r)
    (hp : K.isofibrations p ∧ IsRepresentableEquivalence p)
    (hq : K.isofibrations q ∧ IsRepresentableEquivalence q) :
    K.isofibrations (commaMap K f g f' g' r p q hg hf) ∧
      IsRepresentableEquivalence (commaMap K f g f' g' r p q hg hf) :=
  ⟨isofibration_commaMap K f g f' g' r p q hg hf hr.1 hp.1 hq.1,
    isRepresentableEquivalence_commaMap K f g f' g' r p q hg hf hr.2 hp.2 hq.2⟩

end

end LeanFormalizations.InfinityCosmos
