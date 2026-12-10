module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-!
# Coface indices after joining with a point

In the ordered sum used by HTT Definition 1.2.8.1, adjoining a one-element block
on the left shifts the omitted vertex of a coface by one. Adjoining it on the
right leaves the original index inside the enlarged ordinal.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

/-- Prepending a single vertex enlarges the ordinal by one. This is the
identity on values with the arithmetic identification of the two lengths. -/
def prefixPointOrdinalIso (n : ℕ) : tensorObjOf ⦋0⦌ ⦋n⦌ ≅ ⦋n + 1⦌ :=
  eqToIso (by simp [tensorObjOf])

/-- The arithmetic identification of the prefixed ordinal preserves vertex values. -/
theorem prefixPointOrdinalIso_value (n : ℕ) (j : Fin ((tensorObjOf ⦋0⦌ ⦋n⦌).len + 1)) :
    ((prefixPointOrdinalIso n).hom.toOrderHom j).val = j.val := by
  simp [prefixPointOrdinalIso, SimplexCategory.eqToHom_toOrderHom]

private theorem pointInl_value (n : ℕ) (j : Fin 1) :
    (prefixPointOrdinalIso n).hom.toOrderHom ((inl' ⦋0⦌ ⦋n⦌).toOrderHom j) = 0 := by
  apply Fin.ext
  rw [prefixPointOrdinalIso_value, inl'_eval]
  simp [Subsingleton.elim j 0]

private theorem pointInr_value (n : ℕ) (j : Fin (n + 1)) :
    (prefixPointOrdinalIso n).hom.toOrderHom ((inr' ⦋0⦌ ⦋n⦌).toOrderHom j) = j.succ := by
  apply Fin.ext
  rw [prefixPointOrdinalIso_value, inr'_eval]
  simp [Nat.add_comm]

private theorem inlPoint_value (n : ℕ) (j : Fin (n + 1)) :
    (inl' ⦋n⦌ ⦋0⦌).toOrderHom j = j.castSucc := by
  rw [inl'_eval]
  rfl

private theorem inrPoint_value (n : ℕ) (j : Fin 1) :
    (inr' ⦋n⦌ ⦋0⦌).toOrderHom j = Fin.last (n + 1) := by
  rw [inr'_eval]
  apply Fin.ext
  simp [Subsingleton.elim j 0]

/-- Prepending a point shifts the coface index by one. -/
theorem tensorHomOf_point_delta {n : ℕ} (i : Fin (n + 2)) :
    tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) ≫ (prefixPointOrdinalIso (n + 1)).hom =
      (prefixPointOrdinalIso n).hom ≫ SimplexCategory.δ i.succ := by
  refine tensorObj_hom_ext (x := .of ⦋0⦌) (y := .of ⦋n⦌) (z := .of ⦋n + 2⦌) _ _ ?_ ?_
  · have h := inl_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌)
      (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n + 1⦌) (𝟙 _) (SimplexCategory.δ i)
    change inl' ⦋0⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) = _ at h
    change inl' ⦋0⦌ ⦋n⦌ ≫ (tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) ≫ _) =
      inl' ⦋0⦌ ⦋n⦌ ≫ _
    rw [← Category.assoc, h]
    change (𝟙 ⦋0⦌ ≫ inl' ⦋0⦌ ⦋n + 1⦌) ≫ _ = _
    rw [Category.id_comp]
    ext j : 3
    change (prefixPointOrdinalIso (n + 1)).hom.toOrderHom ((inl' ⦋0⦌ ⦋n + 1⦌).toOrderHom j) =
      i.succ.succAbove ((prefixPointOrdinalIso n).hom.toOrderHom ((inl' ⦋0⦌ ⦋n⦌).toOrderHom j))
    simp [pointInl_value]
  · have h := inr_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌)
      (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n + 1⦌) (𝟙 _) (SimplexCategory.δ i)
    change inr' ⦋0⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) = _ at h
    change inr' ⦋0⦌ ⦋n⦌ ≫ (tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) ≫ _) =
      inr' ⦋0⦌ ⦋n⦌ ≫ _
    rw [← Category.assoc, h]
    ext j : 3
    change (prefixPointOrdinalIso (n + 1)).hom.toOrderHom
        ((inr' ⦋0⦌ ⦋n + 1⦌).toOrderHom (i.succAbove j)) =
      i.succ.succAbove ((prefixPointOrdinalIso n).hom.toOrderHom ((inr' ⦋0⦌ ⦋n⦌).toOrderHom j))
    simp [pointInr_value]

/-- Appending a point keeps the coface index inside the original block. -/
theorem tensorHomOf_delta_point {n : ℕ} (i : Fin (n + 2)) :
    tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) = SimplexCategory.δ i.castSucc := by
  refine tensorObj_hom_ext (x := .of ⦋n⦌) (y := .of ⦋0⦌) (z := .of ⦋n + 2⦌) _ _ ?_ ?_
  · have h := inl_comp_tensorHom (x₁ := .of ⦋n⦌) (y₁ := .of ⦋n + 1⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) (SimplexCategory.δ i) (𝟙 _)
    change inl' ⦋n⦌ ⦋0⦌ ≫ tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) = _ at h
    change inl' ⦋n⦌ ⦋0⦌ ≫ tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) = _
    rw [h]
    change SimplexCategory.δ i ≫ inl' ⦋n + 1⦌ ⦋0⦌ =
      inl' ⦋n⦌ ⦋0⦌ ≫ SimplexCategory.δ i.castSucc
    ext j : 3
    change (inl' ⦋n + 1⦌ ⦋0⦌).toOrderHom (i.succAbove j) =
      i.castSucc.succAbove ((inl' ⦋n⦌ ⦋0⦌).toOrderHom j)
    simp [inlPoint_value]
  · have h := inr_comp_tensorHom (x₁ := .of ⦋n⦌) (y₁ := .of ⦋n + 1⦌)
      (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) (SimplexCategory.δ i) (𝟙 _)
    change inr' ⦋n⦌ ⦋0⦌ ≫ tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) = _ at h
    change inr' ⦋n⦌ ⦋0⦌ ≫ tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) = _
    rw [h]
    change 𝟙 ⦋0⦌ ≫ inr' ⦋n + 1⦌ ⦋0⦌ = _
    rw [Category.id_comp]
    change inr' ⦋n + 1⦌ ⦋0⦌ = inr' ⦋n⦌ ⦋0⦌ ≫ SimplexCategory.δ i.castSucc
    ext j : 3
    change (inr' ⦋n + 1⦌ ⦋0⦌).toOrderHom j =
      i.castSucc.succAbove ((inr' ⦋n⦌ ⦋0⦌).toOrderHom j)
    rw [inrPoint_value, inrPoint_value, Fin.succAbove_of_le_castSucc]
    · rfl
    · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)

example : tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 5)) =
    SimplexCategory.δ (1 : Fin 6) := by
  simpa [prefixPointOrdinalIso] using tensorHomOf_point_delta (0 : Fin 5)

example : tensorHomOf (SimplexCategory.δ (Fin.last 4)) (𝟙 ⦋0⦌) =
    SimplexCategory.δ (4 : Fin 6) :=
  tensorHomOf_delta_point (Fin.last 4)

end LeanFormalizations.Quasicategories
