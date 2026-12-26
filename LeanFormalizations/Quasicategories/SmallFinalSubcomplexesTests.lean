/-
Copyright (c) 2026 The Lean Formalizations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Lean Formalizations contributors
-/
import LeanFormalizations.Quasicategories.SmallFinalSubcomplexes

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial Cardinal

noncomputable section

private abbrev Product := (Δ[1] : SSet.{0}) ⊗ nerve (Codiscrete ℕ)

private def labeledArrow : (Δ[1] : SSet.{0}) ⟶ Product :=
  lift (𝟙 _) ((codiscreteNerveHomEquivVertices (Δ[1] : SSet.{0}) ℕ).symm fun x ↦
    Codiscrete.mk ((stdSimplex.obj₀Equiv x).val))

-- The test map projects onto the actual walking edge, with its endpoints carrying distinct labels.
example : labeledArrow ≫ fst _ _ = 𝟙 (Δ[1] : SSet.{0}) :=
  lift_fst _ _

example :
    ∃ A : SmallFinalSubcomplex Product (ℵ₀ : Cardinal.{0}), yonedaEquiv labeledArrow ∈ A.val.obj (op ⦋1⦌) :=
  (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0).exists_mem_smallFinalSubcomplex
    (D := ℕ) (by rw [Cardinal.mk_nat]) (yonedaEquiv labeledArrow)

-- Countably many stages lie in one stage at the first uncountable cardinal.
example (a : ℕ → SmallFinalSubcomplex
    ((Δ[1] : SSet.{0}) ⊗ nerve (Codiscrete (ℵ₁ : Cardinal.{0}).out)) (ℵ₁ : Cardinal.{0})) :
    ∃ b, ∀ i, a i ≤ b := by
  let κ : Cardinal.{0} := ℵ₁
  have hC : IsKappaFiltered (Δ[1] : SSet.{0}) κ :=
    isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph_one
  have h := hC.nerve_smallFinalSubcomplex (D := κ.out) (le_of_eq (Cardinal.mk_out κ).symm)
  have hsmall : HasCardinalLT ℕ κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (by rw [Cardinal.mk_nat]; exact Cardinal.aleph0_lt_aleph_one)
  have hrange : HasCardinalLT (Set.range a) κ :=
    hsmall.of_surjective (fun i ↦ ⟨a i, Set.mem_range_self i⟩) (by
      rintro ⟨_, i, rfl⟩
      exact ⟨i, rfl⟩)
  obtain ⟨b, hb⟩ := exists_upperBound_of_isKappaFiltered_nerve h (Set.range a) hrange
  exact ⟨b, fun i ↦ hb _ (Set.mem_range_self i)⟩
