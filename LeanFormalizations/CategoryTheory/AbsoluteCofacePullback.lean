module

public import LeanFormalizations.CategoryTheory.AbsoluteSplitPullback
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

public section

open CategoryTheory Limits SimplexCategory
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Cisinski312

/-- The two omitted vertices in the coface square are `i.castSucc` and
`j.succ`, with `i ≤ j`. The assertion is absolute: it holds after every
functor from the actual simplex category, without preservation assumptions. -/
theorem coface_square_absolute_normalized {E : Type u} [Category.{v} E]
    (F : SimplexCategory ⥤ E) {m : ℕ} (i j : Fin (m + 2)) (h : i ≤ j) :
    IsPullback (F.map (SimplexCategory.δ i)) (F.map (SimplexCategory.δ j))
      (F.map (SimplexCategory.δ j.succ))
      (F.map (SimplexCategory.δ i.castSucc)) := by
  by_cases hi : i = Fin.last (m + 1)
  · -- The adjacent last vertices: flip the square, retract on the other side.
    have hj : j = Fin.last (m + 1) := by
      apply Fin.ext
      have hjl := j.isLt
      have hh : i.val ≤ j.val := h
      have hiv : i.val = m + 1 := congrArg Fin.val hi
      change j.val = m + 1
      omega
    subst i
    subst j
    let r : Fin (m + 1) := Fin.last m
    let e : Fin (m + 2) := Fin.last (m + 1)
    have he : e = r.succ := by apply Fin.ext; rfl
    have sq : CommSq (SimplexCategory.δ e) (SimplexCategory.δ e)
        (SimplexCategory.δ e.castSucc) (SimplexCategory.δ e.succ) :=
      ⟨(SimplexCategory.δ_comp_δ (le_refl e)).symm⟩
    have hr : SimplexCategory.δ e ≫ SimplexCategory.σ r = 𝟙 ⦋m⦌ :=
      SimplexCategory.δ_comp_σ_succ' he
    have hq : SimplexCategory.δ e.succ ≫ SimplexCategory.σ e = 𝟙 ⦋m + 1⦌ :=
      SimplexCategory.δ_comp_σ_succ
    have hp : SimplexCategory.δ e.castSucc ≫ SimplexCategory.σ r.castSucc =
        𝟙 ⦋m + 1⦌ := by
      apply SimplexCategory.δ_comp_σ_succ'
      apply Fin.ext
      rfl
    have hc : SimplexCategory.δ e.succ ≫ SimplexCategory.σ r.castSucc =
        SimplexCategory.σ r ≫ SimplexCategory.δ e := by
      apply SimplexCategory.δ_comp_σ_of_gt
      change m < m + 1
      omega
    exact (LeanFormalizations.AbsoluteSplitPullback.split_square_absolute
      F sq (SimplexCategory.σ r) (SimplexCategory.σ e)
      (SimplexCategory.σ r.castSucc) hr hq hp hc).flip
  · -- All other pairs, including the last nonadjacent omitted vertex.
    have hiv : i.val ≤ m := by
      have hit := i.isLt
      have hine : i.val ≠ m + 1 := fun hh => hi (Fin.ext hh)
      omega
    let r : Fin (m + 1) := ⟨min j.val m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hir : i ≤ r.castSucc := by
      change i.val ≤ min j.val m
      exact le_min (show i.val ≤ j.val from h) hiv
    have hjr : j = r.castSucc ∨ j = r.succ := by
      by_cases hj : j.val ≤ m
      · left
        apply Fin.ext
        change j.val = min j.val m
        exact (min_eq_left hj).symm
      · right
        apply Fin.ext
        change j.val = min j.val m + 1
        have hjt := j.isLt
        rw [min_eq_right (by omega : m ≤ j.val)]
        omega
    have sq : CommSq (SimplexCategory.δ i) (SimplexCategory.δ j)
        (SimplexCategory.δ j.succ) (SimplexCategory.δ i.castSucc) :=
      ⟨SimplexCategory.δ_comp_δ h⟩
    have hr : SimplexCategory.δ j ≫ SimplexCategory.σ r = 𝟙 ⦋m⦌ := by
      rcases hjr with e | e
      · exact SimplexCategory.δ_comp_σ_self' e
      · exact SimplexCategory.δ_comp_σ_succ' e
    have hq : SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ i =
        𝟙 ⦋m + 1⦌ := SimplexCategory.δ_comp_σ_self
    have hp : SimplexCategory.δ j.succ ≫ SimplexCategory.σ r.succ =
        𝟙 ⦋m + 1⦌ := by
      rcases hjr with e | e
      · apply SimplexCategory.δ_comp_σ_self'
        apply Fin.ext
        change j.val + 1 = r.val + 1
        exact congrArg (fun t : ℕ => t + 1) (congrArg Fin.val e)
      · exact SimplexCategory.δ_comp_σ_succ' (congrArg Fin.succ e)
    have hc : SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ r.succ =
        SimplexCategory.σ r ≫ SimplexCategory.δ i :=
      SimplexCategory.δ_comp_σ_of_le hir
    exact LeanFormalizations.AbsoluteSplitPullback.split_square_absolute
      F sq (SimplexCategory.σ r) (SimplexCategory.σ i) (SimplexCategory.σ r.succ)
      hr hq hp hc

/-- Cisinski Lemma 3.1.12 in the original omitted-vertex indexing.
The dimension in the book is `m+2`, and any `a < b` is allowed.
The four maps are the actual cofaces of the displayed square, not a
pullback along chosen isomorphisms. -/
theorem coface_square_absolute {E : Type u} [Category.{v} E]
    (F : SimplexCategory ⥤ E) {m : ℕ} (a b : Fin (m + 3)) (h : a < b) :
    IsPullback
      (F.map (SimplexCategory.δ (a.castLT (show a.val < m + 2 from by
        have _ha : a.val < b.val := h
        have _hb := b.isLt
        omega))))
      (F.map (SimplexCategory.δ (b.pred h.ne_zero)))
      (F.map (SimplexCategory.δ b)) (F.map (SimplexCategory.δ a)) := by
  let i : Fin (m + 2) := a.castLT (by
    have ha : a.val < b.val := h
    have hb := b.isLt
    omega)
  let j : Fin (m + 2) := b.pred h.ne_zero
  have hi : i.castSucc = a := by apply Fin.ext; rfl
  have hj : j.succ = b := by
    dsimp only [j]
    rw [Fin.succ_pred]
  have hle : i ≤ j := by
    have hjv := congrArg Fin.val hj
    change j.val + 1 = b.val at hjv
    change a.val ≤ j.val
    have hab : a.val < b.val := h
    omega
  simpa only [hi, hj] using coface_square_absolute_normalized F i j hle


/-- The actual standard-simplex square of simplicial sets appearing in
Cisinski 3.1.12 is absolutely Cartesian in `SSet`. This includes arbitrary
functors out of simplicial sets by precomposition with the actual
cosimplicial representable simplex functor. -/
theorem stdSimplex_coface_square_absolute {E : Type u} [Category.{v} E]
    (F : SSet.{w} ⥤ E) {m : ℕ} (a b : Fin (m + 3)) (h : a < b) :
    IsPullback
      (F.map (SSet.stdSimplex.{w}.δ (a.castLT (show a.val < m + 2 from by
        have _ha : a.val < b.val := h
        have _hb := b.isLt
        omega))))
      (F.map (SSet.stdSimplex.{w}.δ (b.pred h.ne_zero)))
      (F.map (SSet.stdSimplex.{w}.δ b)) (F.map (SSet.stdSimplex.{w}.δ a)) := by
  simpa only [CategoryTheory.Functor.comp_map, CosimplicialObject.δ] using
    coface_square_absolute (SSet.stdSimplex.{w} ⋙ F) a b h

end LeanFormalizations.Cisinski312
