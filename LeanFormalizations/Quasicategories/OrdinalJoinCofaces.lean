module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-!
# Cofaces of ordinal joins

For joined standard simplices in HTT Definition 1.2.8.1, a coface
omits the corresponding vertex in its own block. In the second block
the index is shifted by the vertex count of the first. These formulas
apply to both factors in the comparison of HTT Lemma 2.1.2.3.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

/-- The ordinal obtained by increasing the left simplex degree, with the
arithmetic identification of its dimension. -/
def joinLeftCofaceOrdinalIso (m n : ℕ) : tensorObjOf ⦋m + 1⦌ ⦋n⦌ ≅ ⦋m + n + 2⦌ :=
  eqToIso (congrArg SimplexCategory.mk (by omega : (m + 1) + n + 1 = m + n + 2))

/-- Normalizing the dimension of the joined ordinal preserves vertex indices. -/
theorem joinLeftCofaceOrdinalIso_val (m n : ℕ)
    (i : Fin ((tensorObjOf ⦋m + 1⦌ ⦋n⦌).len + 1)) :
    ((joinLeftCofaceOrdinalIso m n).hom.toOrderHom i).val = i.val := by
  simp [joinLeftCofaceOrdinalIso, SimplexCategory.eqToHom_toOrderHom]

private theorem inl_val (A B : SimplexCategory) (i : Fin (A.len + 1)) :
    ((inl' A B).toOrderHom i).val = i.val :=
  congrArg Fin.val (inl'_eval A B i)

private theorem inr_val (A B : SimplexCategory) (i : Fin (B.len + 1)) :
    ((inr' A B).toOrderHom i).val = A.len + 1 + i.val :=
  congrArg Fin.val (inr'_eval A B i)

private theorem coface_val {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom j).val = if j.val < i.val then j.val else j.val + 1 := by
  change (i.succAbove j).val = _
  simp [Fin.succAbove, Fin.lt_def, apply_ite]

/-- Joining a left coface with an identity omits the same vertex index. -/
theorem tensorHomOf_delta_id {m n : ℕ} (i : Fin (m + 2)) :
    tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) ≫ (joinLeftCofaceOrdinalIso m n).hom =
      SimplexCategory.δ (⟨i.val, by have hi := i.isLt; omega⟩ : Fin (m + n + 3)) := by
  let j : Fin (m + n + 3) := ⟨i.val, by have hi := i.isLt; omega⟩
  refine tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of ⦋n⦌) (z := .of ⦋m + n + 2⦌) _ _ ?_ ?_
  · have h : inl' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) =
        SimplexCategory.δ i ≫ inl' ⦋m + 1⦌ ⦋n⦌ :=
      inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m + 1⦌)
        (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n⦌) (SimplexCategory.δ i) (𝟙 _)
    change inl' ⦋m⦌ ⦋n⦌ ≫ (tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) ≫ _) = inl' _ _ ≫ SimplexCategory.δ j
    rw [← Category.assoc, h]
    ext k : 3
    apply Fin.ext
    change ((joinLeftCofaceOrdinalIso m n).hom.toOrderHom
        ((inl' ⦋m + 1⦌ ⦋n⦌).toOrderHom ((SimplexCategory.δ i).toOrderHom k))).val =
      ((SimplexCategory.δ j).toOrderHom ((inl' ⦋m⦌ ⦋n⦌).toOrderHom k)).val
    simp only [joinLeftCofaceOrdinalIso_val, inl_val, coface_val, j]
  · have h : inr' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) =
        𝟙 ⦋n⦌ ≫ inr' ⦋m + 1⦌ ⦋n⦌ :=
      inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m + 1⦌)
        (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n⦌) (SimplexCategory.δ i) (𝟙 _)
    change inr' ⦋m⦌ ⦋n⦌ ≫ (tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) ≫ _) = inr' _ _ ≫ SimplexCategory.δ j
    rw [← Category.assoc, h, Category.id_comp]
    ext k : 3
    apply Fin.ext
    change ((joinLeftCofaceOrdinalIso m n).hom.toOrderHom ((inr' ⦋m + 1⦌ ⦋n⦌).toOrderHom k)).val =
      ((SimplexCategory.δ j).toOrderHom ((inr' ⦋m⦌ ⦋n⦌).toOrderHom k)).val
    simp only [joinLeftCofaceOrdinalIso_val, inr_val, coface_val, SimplexCategory.len_mk, j]
    have hi := i.isLt
    split <;> omega

/-- Joining an identity with a right coface shifts the omitted index by the
number of vertices of the left simplex. -/
theorem tensorHomOf_id_delta {m n : ℕ} (i : Fin (n + 2)) :
    tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ (⟨m + 1 + i.val, by have hi := i.isLt; omega⟩ : Fin (m + n + 3)) := by
  let j : Fin (m + n + 3) := ⟨m + 1 + i.val, by have hi := i.isLt; omega⟩
  refine tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of ⦋n⦌) (z := .of ⦋m + n + 2⦌) _ _ ?_ ?_
  · have h : inl' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) =
        𝟙 ⦋m⦌ ≫ inl' ⦋m⦌ ⦋n + 1⦌ :=
      inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m⦌)
        (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n + 1⦌) (𝟙 _) (SimplexCategory.δ i)
    change inl' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) = inl' _ _ ≫ SimplexCategory.δ j
    rw [h, Category.id_comp]
    ext k : 3
    apply Fin.ext
    change ((inl' ⦋m⦌ ⦋n + 1⦌).toOrderHom k).val =
      ((SimplexCategory.δ j).toOrderHom ((inl' ⦋m⦌ ⦋n⦌).toOrderHom k)).val
    simp only [inl_val, coface_val, j]
    have hk : k.val < m + 1 := k.isLt
    split <;> omega
  · have h : inr' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) =
        SimplexCategory.δ i ≫ inr' ⦋m⦌ ⦋n + 1⦌ :=
      inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m⦌)
        (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n + 1⦌) (𝟙 _) (SimplexCategory.δ i)
    change inr' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) = inr' _ _ ≫ SimplexCategory.δ j
    rw [h]
    ext k : 3
    apply Fin.ext
    change ((inr' ⦋m⦌ ⦋n + 1⦌).toOrderHom ((SimplexCategory.δ i).toOrderHom k)).val =
      ((SimplexCategory.δ j).toOrderHom ((inr' ⦋m⦌ ⦋n⦌).toOrderHom k)).val
    simp only [inr_val, coface_val, SimplexCategory.len_mk, j, Nat.add_lt_add_iff_left]
    split <;> omega

-- Both factors are nontrivial, so the block distinction affects the answer.
example :
    tensorHomOf (𝟙 ⦋2⦌) (SimplexCategory.δ (1 : Fin 4)) = SimplexCategory.δ (4 : Fin 7) :=
  tensorHomOf_id_delta (1 : Fin 4)

example :
    tensorHomOf (SimplexCategory.δ (1 : Fin 4)) (𝟙 ⦋2⦌) ≫ (joinLeftCofaceOrdinalIso 2 2).hom =
      SimplexCategory.δ (1 : Fin 7) :=
  tensorHomOf_delta_id (1 : Fin 4)

example :
    tensorHomOf (𝟙 ⦋2⦌) (SimplexCategory.δ (Fin.last 3)) = SimplexCategory.δ (Fin.last 6) :=
  tensorHomOf_id_delta (Fin.last 3)

end LeanFormalizations.Quasicategories
