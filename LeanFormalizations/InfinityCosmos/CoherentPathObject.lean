/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under MIT OR Apache-2.0 as described in the file LICENSE.
-/
module

public import LeanFormalizations.InfinityCosmos.CoherentEndpointPair
public import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos

/-!
The original RV Exercise 1.2.iii: the path object obtained from the
walking coherent isomorphism, with the actual constant-family map and
the ordered endpoint pair.  No choice of replacement path object.
-/

public section

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable (K : InfinityCosmos C) (A : C)

/-- The actual constant coherent family is a representable equivalence. -/
theorem representableEquivalence_coherentDiagonal :
    IsRepresentableEquivalence (K.cotensor SSet.coherentIso.{v} A).diagonal := by
  intro X
  refine SSet.categoricalEquivalences.of_postcomp _ _
    (K.representableEquivalence_coherentSourceEvaluation A X) ?_
  rw [← Functor.map_comp, K.diagonal_coherentSourceEvaluation A,
    (eCoyoneda SSet.{v} X).map_id A]
  exact SSet.categoricalEquivalences.id_mem _

/-- The two specified maps factor the actual ordinary diagonal, as in RV 1.2.iii. -/
theorem coherentPathObject [HasBinaryProduct A A] :
    IsRepresentableEquivalence (K.cotensor SSet.coherentIso.{v} A).diagonal ∧
      K.isofibrations (prod.lift (K.coherentSourceEvaluation A) (K.coherentTargetEvaluation A)) ∧
      (K.cotensor SSet.coherentIso.{v} A).diagonal ≫
        prod.lift (K.coherentSourceEvaluation A) (K.coherentTargetEvaluation A) =
          prod.lift (𝟙 A) (𝟙 A) := by
  refine ⟨K.representableEquivalence_coherentDiagonal A, K.isofibration_coherentEndpointPair A, ?_⟩
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, K.diagonal_coherentSourceEvaluation A]
  · simp only [Category.assoc, prod.lift_snd, K.diagonal_coherentTargetEvaluation A]

/-- No supplementary binary product hypothesis: use the product of the cosmos. -/
theorem coherentPathObject_of_cosmos :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    IsRepresentableEquivalence (K.cotensor SSet.coherentIso.{v} A).diagonal ∧
      K.isofibrations (prod.lift (K.coherentSourceEvaluation A) (K.coherentTargetEvaluation A)) ∧
      (K.cotensor SSet.coherentIso.{v} A).diagonal ≫
        prod.lift (K.coherentSourceEvaluation A) (K.coherentTargetEvaluation A) =
          prod.lift (𝟙 A) (𝟙 A) := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  exact K.coherentPathObject A

end

end LeanFormalizations.InfinityCosmos
