module

public import RiehlVerity.InfinityCosmos.CotensorRestrictionIsofibration
public import LeanFormalizations.InfinityCosmos.GenericArrow

import LeanFormalizations.Quasicategories.FinalObjects
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The ordered endpoint pair of an arrow object

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Definition 3.2.1, p. 68](https://math.jhu.edu/~eriehl/elements.pdf#page=82).
The two vertex evaluations exhibit the cotensor by the boundary of the interval as a binary
product. Restriction from the interval followed by this comparison gives the isofibration
`(p₁, p₀)`, with codomain first and domain second. Each individual evaluation is an
isofibration by pulling back the map to a terminal object.

The proof uses Mathlib's
[constant simplicial maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Basic.lean#L50-L67),
[boundary simplices below the top dimension](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L78-L84)
and [boundary faces and extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L168-L204)
by Johan Commelin, Kim Morrison and Adam Topaz (copyright (c) 2021 Kim Morrison).
The [simplicial Yoneda equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L153-L156)
and [vertices and faces of the standard interval](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L236-L247)
are by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison).
The [terminal zero-simplex](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L96-L101)
is by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou).
The [terminal tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L51-L54)
is by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz).
The [enriched precomposition law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L75-L84)
is by Joël Riou (copyright (c) 2024 Joël Riou).

The [binary fan criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryFan.lean#L131-L149),
[symmetry of a limiting binary fan](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryFan.lean#L185-L193),
[binary product extensionality and projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L77-L106),
[chosen terminal object](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Terminal.lean#L96-L104)
and [isomorphism between terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L141-L146)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
The [comparison of limiting cones](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/IsLimit.lean#L152-L160)
is by Reid Barton, Mario Carneiro, Kim Morrison and Floris van Doorn
(copyright (c) 2018 Kim Morrison).
The [product pullback over a terminal object](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L37-L53)
is by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable (K : InfinityCosmos C) (A : C)

private def boundaryVertex (i : Fin 2) : (∂Δ[1] : SSet.{v}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by
    rw [boundary_obj_eq_univ 0 1 (by decide)]
    trivial⟩

/-- Evaluation of the boundary cotensor at vertex `i` of the interval. -/
def boundaryEndpoint (i : Fin 2) : (K.cotensor ∂Δ[1] A).obj ⟶ A :=
  (K.cotensor ∂Δ[1] A).restrict (SimplicialCotensor.unit A)
    (SSet.const (boundaryVertex i))

/-- Evaluating the interval cotensor at a vertex factors through the boundary restriction. -/
@[reassoc]
theorem restrict_boundaryEndpoint (i : Fin 2) :
    (K.cotensor Δ[1] A).restrict (K.cotensor ∂Δ[1] A) (boundary 1).ι ≫
      K.boundaryEndpoint A i = (K.cotensor Δ[1] A).intervalEndpoint i :=
  (SimplicialCotensor.restrict_comp (SimplicialCotensor.unit A)
    (K.cotensor ∂Δ[1] A) (K.cotensor Δ[1] A)
    (SSet.const (boundaryVertex i)) (boundary 1).ι).symm

private theorem boundaryFace_eq_const (i : Fin 2) :
    (SSet.boundary.ι i : Δ[0] ⟶ (∂Δ[1] : SSet.{v})) =
      SSet.const (boundaryVertex (if i = 0 then 1 else 0)) := by
  rw [← cancel_mono (boundary 1).ι, boundary.ι_ι]
  simp only [SSet.const_comp]
  fin_cases i
  · exact stdSimplex.δ_zero_eq_const
  · exact stdSimplex.δ_one_eq_const

private theorem boundaryEndpoint_homEquiv {X : C} (f : X ⟶ (K.cotensor ∂Δ[1] A).obj)
    (i : Fin 2) :
    (SimplicialCotensor.unit A).homEquiv X (f ≫ K.boundaryEndpoint A i) =
      SSet.const (boundaryVertex i) ≫ (K.cotensor ∂Δ[1] A).homEquiv X f := by
  simp only [boundaryEndpoint, SimplicialCotensor.homEquiv_apply,
    eHomWhiskerRight_comp, SimplicialCotensor.eval_restrict_assoc]

private def zeroToUnit : (Δ[0] : SSet.{v}) ≅ 𝟙_ SSet.{v} :=
  stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

private theorem boundaryEndpoint_eq_iff {X : C} (f : X ⟶ (K.cotensor ∂Δ[1] A).obj)
    (g : X ⟶ A) (i : Fin 2) :
    f ≫ K.boundaryEndpoint A i = g ↔
      (SSet.const (boundaryVertex i) : (Δ[0] : SSet.{v}) ⟶ _) ≫
        (K.cotensor ∂Δ[1] A).homEquiv X f =
      zeroToUnit.hom ≫ (SimplicialCotensor.unit A).homEquiv X g := by
  rw [← SSet.comp_const zeroToUnit.hom (boundaryVertex i), Category.assoc,
    ← boundaryEndpoint_homEquiv, cancel_epi]
  exact ((SimplicialCotensor.unit A).homEquiv X).injective.eq_iff.symm

/-- Evaluation at vertex one and vertex zero exhibits the boundary cotensor as a binary product. -/
def boundaryCotensorIsLimit :
    IsLimit (BinaryFan.mk (K.boundaryEndpoint A 1) (K.boundaryEndpoint A 0)) := by
  let lift (s : BinaryFan A A) : s.pt ⟶ (K.cotensor ∂Δ[1] A).obj :=
    let e := (SimplicialCotensor.unit A).homEquiv s.pt
    ((K.cotensor ∂Δ[1] A).homEquiv s.pt).symm
      (Quasicategories.boundaryOneOfVertices (SSet.yonedaEquiv (zeroToUnit.hom ≫ e s.snd))
        (SSet.yonedaEquiv (zeroToUnit.hom ≫ e s.fst)))
  refine BinaryFan.isLimitMk lift ?_ ?_ ?_
  · intro s
    rw [boundaryEndpoint_eq_iff, ← (show SSet.boundary.ι (0 : Fin 2) = SSet.const (boundaryVertex 1) from
      boundaryFace_eq_const 0)]
    dsimp only [lift]
    rw [Equiv.apply_symm_apply, Quasicategories.boundaryOneOfVertices_face, ite_eq_left rfl]
  · intro s
    rw [boundaryEndpoint_eq_iff, ← (show SSet.boundary.ι (1 : Fin 2) = SSet.const (boundaryVertex 0) from
      boundaryFace_eq_const 1)]
    dsimp only [lift]
    rw [Equiv.apply_symm_apply, Quasicategories.boundaryOneOfVertices_face,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  · intro s m h₁ h₀
    rw [boundaryEndpoint_eq_iff] at h₁ h₀
    apply ((K.cotensor ∂Δ[1] A).homEquiv s.pt).injective
    apply SSet.boundary.hom_ext
    intro i
    dsimp only [lift]
    rw [Equiv.apply_symm_apply, Quasicategories.boundaryOneOfVertices_face, boundaryFace_eq_const]
    fin_cases i
    · exact h₁
    · exact h₀

section

variable [HasBinaryProduct A A]

/-- The canonical comparison with the binary product, ordered as codomain then domain. -/
def boundaryCotensorIsoProd : (K.cotensor ∂Δ[1] A).obj ≅ A ⨯ A :=
  (K.boundaryCotensorIsLimit A).conePointUniqueUpToIso (limit.isLimit (pair A A))

/-- The first projection of the comparison is evaluation at vertex one. -/
@[reassoc (attr := simp)]
theorem boundaryCotensorIsoProd_hom_fst :
    (K.boundaryCotensorIsoProd A).hom ≫ prod.fst = K.boundaryEndpoint A 1 :=
  prod.lift_fst _ _

/-- The second projection of the comparison is evaluation at vertex zero. -/
@[reassoc (attr := simp)]
theorem boundaryCotensorIsoProd_hom_snd :
    (K.boundaryCotensorIsoProd A).hom ≫ prod.snd = K.boundaryEndpoint A 0 :=
  prod.lift_snd _ _

/-- The boundary restriction followed by the comparison is the ordered pair `(p₁, p₀)`. -/
theorem restrict_boundaryCotensorIsoProd_hom :
    (K.cotensor Δ[1] A).restrict (K.cotensor ∂Δ[1] A) (boundary 1).ι ≫
      (K.boundaryCotensorIsoProd A).hom =
      prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1)
        ((K.cotensor Δ[1] A).intervalEndpoint 0) := by
  apply prod.hom_ext
  · rw [Category.assoc, boundaryCotensorIsoProd_hom_fst, prod.lift_fst, restrict_boundaryEndpoint]
  · rw [Category.assoc, boundaryCotensorIsoProd_hom_snd, prod.lift_snd, restrict_boundaryEndpoint]

/-- The ordered pair `(p₁, p₀)` of endpoint evaluations is an isofibration. -/
theorem isofibration_intervalEndpointPair :
    K.isofibrations (prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1)
      ((K.cotensor Δ[1] A).intervalEndpoint 0)) := by
  rw [← K.restrict_boundaryCotensorIsoProd_hom A]
  exact K.isofibration_comp (K.isofibration_cotensor_restrict A (boundary 1).ι)
    (K.isofibration_of_isIso (K.boundaryCotensorIsoProd A).hom)

end

/-- The ordered endpoint pair is an isofibration for the product supplied by the ∞-cosmos. -/
theorem isofibration_intervalEndpointPair_of_cosmos :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    K.isofibrations (prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1)
      ((K.cotensor Δ[1] A).intervalEndpoint 0)) := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  exact K.isofibration_intervalEndpointPair A

/-- Each individual endpoint evaluation of the interval cotensor is an isofibration. -/
theorem isofibration_intervalEndpoint (i : Fin 2) :
    K.isofibrations ((K.cotensor Δ[1] A).intervalEndpoint i) := by
  let : HasConicalTerminal SSet.{v} C := K.terminal
  let hT : IsTerminal (⊤_ C) := terminalIsTerminal
  let h := K.boundaryCotensorIsLimit A
  have hf := K.isofibration_to_terminal hT (hT.from A)
  have h₀ := K.isofibration_of_isPullback (IsPullback.of_is_product' h hT) hf
  have h₁ := K.isofibration_of_isPullback (IsPullback.of_is_product' (BinaryFan.isLimitFlip h) hT) hf
  have hr := K.isofibration_cotensor_restrict A (boundary 1).ι
  fin_cases i
  · change K.isofibrations ((K.cotensor Δ[1] A).intervalEndpoint 0)
    rw [← K.restrict_boundaryEndpoint A 0]
    exact K.isofibration_comp hr h₀
  · change K.isofibrations ((K.cotensor Δ[1] A).intervalEndpoint 1)
    rw [← K.restrict_boundaryEndpoint A 1]
    exact K.isofibration_comp hr h₁

end

end LeanFormalizations.InfinityCosmos
