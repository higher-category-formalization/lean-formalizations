/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under MIT OR Apache-2.0 as described in the file LICENSE.
-/
module

import LeanFormalizations.InfinityCosmos.CoherentPathObject
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Moving coherent path-object checks for RV Exercise 1.2.iii

The original constant-family map, genuinely different endpoint maps on a
moving coherent family, and the directed-nerve factorization are tested
through an ordinary import of the producer.
-/

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory SimplicialCategory
open scoped Simplicial

namespace LeanFormalizations.RVPathObjectTests

open InfinityCosmos
open SSet Opposite
noncomputable section

private abbrev M : InfinityCosmos QCat.{0} := quasicategoryInfinityCosmos.{0}
private abbrev A : QCat.{0} := ⟨SSet.coherentIso.{0}, inferInstance⟩

/-- The family of constant endomorphisms whose value varies with the actual
coherent-isomorphism parameter. -/
private def family : SSet.coherentIso.{0} ⟶ sHom A A :=
  curry (CartesianMonoidalCategory.snd SSet.coherentIso.{0} SSet.coherentIso.{0})

private def moving : A ⟶ (M.cotensor SSet.coherentIso.{0} A).obj :=
  ((M.cotensor SSet.coherentIso.{0} A).homEquiv A).symm family

private theorem coherentVertices_ne :
    SSet.coherentIso.x₀.{0} ≠ SSet.coherentIso.x₁.{0} := by
  intro h
  have h' := congrArg (fun z : SSet.coherentIso.{0} _⦋0⦌ => z.obj 0) h
  change WalkingIso.zero = WalkingIso.one at h'
  cases h'

set_option backward.isDefEq.respectTransparency false in
private theorem familyEndpoints_ne :
    family.app _ SSet.coherentIso.x₀ ≠ family.app _ SSet.coherentIso.x₁ := by
  intro h
  have h' := congrArg (fun z => z.app (op ⦋0⦌) (𝟙 _) SSet.coherentIso.x₀) h
  apply coherentVertices_ne
  exact h'

/-- The two endpoint maps really differ on a supplied actual nonconstant family. -/
theorem moving_endpoints_ne :
    moving ≫ M.coherentSourceEvaluation A ≠ moving ≫ M.coherentTargetEvaluation A := by
  intro h
  have hFamily : (M.cotensor SSet.coherentIso.{0} A).homEquiv A moving = family :=
    Equiv.apply_symm_apply _ _
  have h₀ := M.coherentSourceEvaluation_homEquiv A moving
  have h₁ := M.coherentTargetEvaluation_homEquiv A moving
  rw [hFamily] at h₀ h₁
  exact familyEndpoints_ne (h₀.trans ((congrArg (homEquiv' A A) h).trans h₁.symm))

/-- The constant-family map is a section of both endpoint maps even in a case
where those endpoint maps differ on an actual coherent family. -/
theorem moving_constant_diagonal :
    (M.cotensor SSet.coherentIso.{0} A).diagonal ≫ M.coherentSourceEvaluation A = 𝟙 A ∧
      (M.cotensor SSet.coherentIso.{0} A).diagonal ≫ M.coherentTargetEvaluation A = 𝟙 A ∧
      IsRepresentableEquivalence (M.cotensor SSet.coherentIso.{0} A).diagonal :=
  ⟨M.diagonal_coherentSourceEvaluation A, M.diagonal_coherentTargetEvaluation A,
    M.representableEquivalence_coherentDiagonal A⟩

/-- The whole actual factorization for a nontrivial directed nerve. -/
theorem directed_path_object :
    let B : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
    let : HasBinaryProducts QCat.{0} := SimplicialBinaryProduct.hasBinaryProducts M
    IsRepresentableEquivalence (M.cotensor SSet.coherentIso.{0} B).diagonal ∧
      M.isofibrations (prod.lift (M.coherentSourceEvaluation B) (M.coherentTargetEvaluation B)) ∧
      (M.cotensor SSet.coherentIso.{0} B).diagonal ≫
        prod.lift (M.coherentSourceEvaluation B) (M.coherentTargetEvaluation B) =
          prod.lift (𝟙 B) (𝟙 B) := by
  intro B
  exact M.coherentPathObject_of_cosmos B

end

end LeanFormalizations.RVPathObjectTests
