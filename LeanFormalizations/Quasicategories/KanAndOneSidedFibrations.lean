module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# Kan fibrations and the two one-sided lifting classes

A Kan fibration has both one-sided lifting properties, as in HTT Remark
2.0.0.5. The two families together contain every positive-dimensional horn
from Definition 2.0.0.3, so the converse holds for their intersection.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet.modelCategoryQuillen (J horn_ι_mem_J)

/-- A simplicial map is a Kan fibration exactly when it is both a left
fibration and a right fibration. -/
theorem kanFibrations_eq_left_inf_right :
    fibrations SSet.{u} = leftFibrations.{u} ⊓ rightFibrations.{u} := by
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  change J.rlp = leftHornInclusions.rlp ⊓ rightHornInclusions.rlp
  apply le_antisymm
  · refine le_inf (antitone_rlp ?_) (antitone_rlp ?_)
    · rintro _ _ _ ⟨i, _⟩
      exact horn_ι_mem_J _ i
    · rintro _ _ _ ⟨i, _⟩
      exact horn_ι_mem_J _ i
  · intro _ _ f hf _ _ j hj
    simp only [J, iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    by_cases hi : i < Fin.last (n + 1)
    · exact hf.1 _ (leftHornInclusions.intro i hi)
    · have hi₀ : 0 < i := by
        simp only [Fin.lt_def, Fin.val_zero, Fin.val_last] at hi ⊢
        omega
      exact hf.2 _ (rightHornInclusions.intro i hi₀)

/-- Every left anodyne map is anodyne. -/
theorem leftAnodyneExtensions_le_anodyneExtensions :
    leftAnodyneExtensions.{u} ≤ SSet.anodyneExtensions.{u} := by
  change leftFibrations.llp ≤ (fibrations SSet.{u}).llp
  rw [kanFibrations_eq_left_inf_right]
  exact antitone_llp inf_le_left

/-- Every right anodyne map is anodyne. -/
theorem rightAnodyneExtensions_le_anodyneExtensions :
    rightAnodyneExtensions.{u} ≤ SSet.anodyneExtensions.{u} := by
  change rightFibrations.llp ≤ (fibrations SSet.{u}).llp
  rw [kanFibrations_eq_left_inf_right]
  exact antitone_llp inf_le_right

-- Collapsing a constant two-point simplicial set is a noninjective Kan fibration.
example : ∃ p : (SimplicialObject.const (Type 0)).obj (Fin 2) ⟶
    (SimplicialObject.const (Type 0)).obj Unit,
    (leftFibrations p ∧ rightFibrations p) ∧ ¬ Function.Injective (p.app (op ⦋0⦌)) := by
  let p : (SimplicialObject.const (Type 0)).obj (Fin 2) ⟶
      (SimplicialObject.const (Type 0)).obj Unit := SSet.const ()
  have hp := (HomotopicalAlgebra.fibration_iff _).1 (SSet.fibration_of_const p)
  rw [kanFibrations_eq_left_inf_right] at hp
  refine ⟨p, hp, fun h ↦ (by decide : (0 : Fin 2) ≠ 1) ?_⟩
  apply h
  rfl

end LeanFormalizations.Quasicategories
