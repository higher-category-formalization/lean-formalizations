/-
Copyright (c) 2026 The Lean Formalizations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Lean Formalizations contributors
-/
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection

open CategoryTheory Limits CartesianMonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

noncomputable section

private abbrev edgeProjection : (Δ[1] : SSet.{0}) ⊗ nerve (Codiscrete Bool) ⟶ Δ[1] :=
  fst _ _

private def labeledBoundary : (∂Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ nerve (Codiscrete Bool) :=
  lift (boundary 1).ι ((codiscreteNerveHomEquivVertices (∂Δ[1] : SSet.{0}) Bool).symm fun v ↦
    Codiscrete.mk (decide (v.val 0 ≠ 0)))

-- Lift the walking edge while preserving its distinct labels at the endpoints.
example :
    ∃ l : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ nerve (Codiscrete Bool),
      (boundary 1).ι ≫ l = labeledBoundary ∧ l ≫ edgeProjection = 𝟙 _ := by
  let sq : CommSq labeledBoundary (boundary 1).ι edgeProjection (𝟙 _) :=
    ⟨(lift_fst _ _).trans (Category.comp_id _).symm⟩
  let : HasLiftingProperty (boundary.{0} 1).ι edgeProjection :=
    trivialKanFibration_fst_nerveCodiscrete (Δ[1] : SSet.{0}) Bool _
      (modelCategoryQuillen.boundary_ι_mem_I 1)
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

-- Empty labels fail the lifting condition already at a base point.
example : ¬ modelCategoryQuillen.I.rlp
    (fst (Δ[0] : SSet.{0}) (nerve (Codiscrete Empty))) := by
  intro h
  let q := fst (Δ[0] : SSet.{0}) (nerve (Codiscrete Empty))
  have hBoundary : IsInitial (∂Δ[0] : SSet.{0}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let sq : CommSq (hBoundary.to _) (boundary 0).ι q (𝟙 _) := ⟨hBoundary.hom_ext _ _⟩
  let : HasLiftingProperty (boundary.{0} 0).ι q :=
    h _ (modelCategoryQuillen.boundary_ι_mem_I 0)
  let x := sq.lift.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let label := (snd (Δ[0] : SSet.{0}) (nerve (Codiscrete Empty))).app (op ⦋0⦌) x
  exact Empty.elim (label.obj 0).as
