module

public import RiehlVerity.InfinityCosmos.ArrowEndpointPair
public import RiehlVerity.InfinityCosmos.CotensorRestrictionEquivalence
public import LeanFormalizations.InfinityCosmos.SimplicialCotensorAction

import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-!
# The ordered endpoint pair of the walking coherent isomorphism

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Lemma 1.2.19, diagram (1.2.20), p. 23](https://math.jhu.edu/~eriehl/elements.pdf#page=37).
The ordered map `(ev₀, ev₁)` restricts the coherent isomorphism cotensor along
the forward edge, takes the two interval evaluations and swaps the factors
into source–target order. Closure under composition and restriction along a monomorphism
uses the ∞-cosmos axioms in [Definition 1.2.1](https://math.jhu.edu/~eriehl/elements.pdf#page=29).
Under the cotensor comparison of [(1.2.7)](https://math.jhu.edu/~eriehl/elements.pdf#page=30),
both evaluations are strict retractions of the diagonal classifying the constant family.

The proof uses Mathlib's
[vertices and forward edge of the coherent isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L145-L158)
by the Johns Hopkins Category Theory Seminar and Arnoud van der Leer
(copyright (c) 2026 Johns Hopkins Category Theory Seminar), and the
[source and target of a simplicial edge](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L75-L79)
by Joël Riou and Arnoud van der Leer (copyright (c) 2025 Joël Riou).
The [constant maps of simplicial sets](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Basic.lean#L50-L67)
are by Johan Commelin, Kim Morrison and Adam Topaz (copyright (c) 2021 Kim Morrison).
The [vertices and faces of the standard interval](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L236-L247)
and [simplicial Yoneda naturality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L307-L340)
are by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison).

The [simplicial unit-hom equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
is by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou).
The [identification of morphisms with vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L63-L66)
and [enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L66-L84)
are by Joël Riou (copyright (c) 2024 Joël Riou).
The [enriched right identity law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L90-L93)
is by Kim Morrison (copyright (c) 2021 Kim Morrison).
The [terminal tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L51-L67)
is by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz).
The [uniqueness of morphisms to a terminal object](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L114-L117),
[product extensionality and projection laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L77-L104)
and [binary product braiding](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L273-L277)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched Limits MonoidalCategory SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable (K : InfinityCosmos C) (A : C)

/-- Evaluation at the target of the coherent isomorphism, with the unit cotensor as target. -/
def coherentTargetEvaluation : (K.cotensor SSet.coherentIso.{v} A).obj ⟶ A :=
  (K.cotensor SSet.coherentIso.{v} A).restrict (SimplicialCotensor.unit A)
    (SSet.const SSet.coherentIso.x₁)

/-- Evaluation at the target sends a represented family to its vertex at the target. -/
theorem coherentTargetEvaluation_homEquiv {X : C}
    (f : X ⟶ (K.cotensor SSet.coherentIso.{v} A).obj) :
    ((K.cotensor SSet.coherentIso.{v} A).homEquiv X f).app _ SSet.coherentIso.x₁ =
      homEquiv' X A (f ≫ K.coherentTargetEvaluation A) := by
  have h : eHomEquiv SSet.{v} (f ≫ K.coherentTargetEvaluation A) =
      SSet.const SSet.coherentIso.x₁ ≫ (K.cotensor SSet.coherentIso.{v} A).homEquiv X f := by
    calc
      _ = (SimplicialCotensor.unit A).homEquiv X (f ≫ K.coherentTargetEvaluation A) := by
        rw [SimplicialCotensor.homEquiv_apply]
        change _ = eId SSet.{v} A ≫ eHomWhiskerRight SSet.{v} (f ≫ K.coherentTargetEvaluation A) A
        ext n x
        exact (congrArg (fun p ↦ p.app n ((eHomEquiv SSet.{v}
          (f ≫ K.coherentTargetEvaluation A)).app n x)) (e_comp_id SSet.{v} X A)).symm
      _ = _ := by
        simp only [coherentTargetEvaluation, SimplicialCotensor.homEquiv_apply,
          eHomWhiskerRight_comp, SimplicialCotensor.eval_restrict_assoc]
  exact (congrArg (SSet.unitHomEquiv _) h).symm

private theorem diagonal_restrict_vertex {J : SSet.{v}} (T : SimplicialCotensor J A)
    (x : J _⦋0⦌) : T.diagonal ≫ T.restrict (SimplicialCotensor.unit A) (SSet.const x) = 𝟙 A := by
  let U := SimplicialCotensor.unit A
  change U.restrict T (SemiCartesianMonoidalCategory.toUnit J) ≫
    T.restrict U (SSet.const x) = 𝟙 U.obj
  have h : SSet.const x ≫ SemiCartesianMonoidalCategory.toUnit J = 𝟙 (𝟙_ SSet.{v}) :=
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  rw [← SimplicialCotensor.restrict_comp, h, SimplicialCotensor.restrict_id]

/-- The constant coherent family is a strict section of evaluation at the source. -/
@[reassoc (attr := simp)]
theorem diagonal_coherentSourceEvaluation :
    (K.cotensor SSet.coherentIso.{v} A).diagonal ≫ K.coherentSourceEvaluation A = 𝟙 A :=
  diagonal_restrict_vertex A (K.cotensor SSet.coherentIso.{v} A) SSet.coherentIso.x₀

/-- The constant coherent family is a strict section of evaluation at the target. -/
@[reassoc (attr := simp)]
theorem diagonal_coherentTargetEvaluation :
    (K.cotensor SSet.coherentIso.{v} A).diagonal ≫ K.coherentTargetEvaluation A = 𝟙 A :=
  diagonal_restrict_vertex A (K.cotensor SSet.coherentIso.{v} A) SSet.coherentIso.x₁

private def forwardEdge : (Δ[1] : SSet.{v}) ⟶ SSet.coherentIso.{v} :=
  SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

private theorem forwardEdge_app_zero :
    forwardEdge.{v}.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = SSet.coherentIso.x₀ := by
  have h : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) =
      SSet.stdSimplex.obj₀Equiv.{v}.symm 0 := by
    rw [SSet.stdSimplex.δ_one_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
    simp
  rw [← h, ← SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, forwardEdge,
    Equiv.apply_symm_apply]
  exact SSet.coherentIso.hom.src_eq

private theorem forwardEdge_app_one :
    forwardEdge.{v}.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = SSet.coherentIso.x₁ := by
  have h : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) =
      SSet.stdSimplex.obj₀Equiv.{v}.symm 1 := by
    rw [SSet.stdSimplex.δ_zero_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
    simp
  rw [← h, ← SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, forwardEdge,
    Equiv.apply_symm_apply]
  exact SSet.coherentIso.hom.tgt_eq

/-- The ordered pair of coherent endpoint evaluations `(ev₀, ev₁)` is an isofibration. -/
theorem isofibration_coherentEndpointPair [HasBinaryProduct A A] :
    K.isofibrations (prod.lift (K.coherentSourceEvaluation A) (K.coherentTargetEvaluation A)) := by
  let : Mono forwardEdge.{v} := by
    rw [forwardEdge, ← Quasicategories.ordinalGroupoidOneIso_forwardEdge]
    let := CompleteSegalSpaces.mono_simplexToOrdinalGroupoid_app.{v} ⦋1⦌
    infer_instance
  let T := K.cotensor SSet.coherentIso.{v} A
  let U := K.cotensor Δ[1] A
  let V := SimplicialCotensor.unit A
  have h₀ : T.restrict U forwardEdge ≫ U.intervalEndpoint 0 = K.coherentSourceEvaluation A := by
    change T.restrict U forwardEdge ≫ U.restrict V
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) = T.restrict V (SSet.const SSet.coherentIso.x₀)
    rw [← SimplicialCotensor.restrict_comp, SSet.const_comp, forwardEdge_app_zero]
  have h₁ : T.restrict U forwardEdge ≫ U.intervalEndpoint 1 = K.coherentTargetEvaluation A := by
    change T.restrict U forwardEdge ≫ U.restrict V
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) = T.restrict V (SSet.const SSet.coherentIso.x₁)
    rw [← SimplicialCotensor.restrict_comp, SSet.const_comp, forwardEdge_app_one]
  have hPair : (T.restrict U forwardEdge ≫ prod.lift (U.intervalEndpoint 1) (U.intervalEndpoint 0)) ≫
      (prod.braiding A A).hom =
        prod.lift (K.coherentSourceEvaluation A) (K.coherentTargetEvaluation A) := by
    apply prod.hom_ext
    · simpa only [Category.assoc, prod.braiding, prod.lift_snd, prod.lift_fst] using h₀
    · simpa only [Category.assoc, prod.braiding, prod.lift_fst, prod.lift_snd] using h₁
  rw [← hPair]
  exact K.isofibration_comp
    (K.isofibration_comp (K.isofibration_cotensor_restrict A forwardEdge)
      (K.isofibration_intervalEndpointPair A))
    (K.isofibration_of_isIso (prod.braiding A A).hom)

/-- The ordered endpoint pair is an isofibration for the product supplied by the ∞-cosmos. -/
theorem isofibration_coherentEndpointPair_of_cosmos :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    K.isofibrations (prod.lift (K.coherentSourceEvaluation A) (K.coherentTargetEvaluation A)) := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  exact K.isofibration_coherentEndpointPair A

end

end LeanFormalizations.InfinityCosmos
