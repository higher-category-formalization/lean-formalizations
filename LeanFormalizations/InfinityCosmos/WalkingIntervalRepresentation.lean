module

public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne

/-!
# The interval representation of the simplex category

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Observation 3.1.7. A level in an n-arrow is a cut of its n+1 lines.
Pulling back cuts gives the first step in Definition 3.1.8.

We use Joël Riou's [bijection with maps to the one-simplex](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplexCategory/ToMkOne.lean)
(Mathlib, 2026, Apache-2.0).
-/

@[expose] public section

open CategoryTheory SimplexCategory Opposite
open scoped Simplicial

namespace LeanFormalizations.WalkingAdjunction.Interval

noncomputable section

variable {m n k : ℕ}

/-- The number of source lines strictly below level `i` after applying `f`. -/
def cut (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (n + 2)) : Fin (m + 2) :=
  toMk₁Equiv.symm (f ≫ toMk₁ i)

theorem toMk₁_cut (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (n + 2)) :
    toMk₁ (cut f i) = f ≫ toMk₁ i :=
  toMk₁Equiv.apply_symm_apply _

theorem lt_cut (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (n + 2)) (j : Fin (m + 1)) :
    j.castSucc < cut f i ↔ (f.toOrderHom j).castSucc < i := by
  rw [← toMk₁_apply_eq_zero_iff, toMk₁_cut, ← toMk₁_apply_eq_zero_iff]
  rfl

private theorem level_le {a b : Fin (k + 2)} :
    a ≤ b ↔ ∀ j : Fin (k + 1), j.castSucc < a → j.castSucc < b := by
  refine ⟨fun h _ hj ↦ hj.trans_le h, fun h ↦ ?_⟩
  by_contra! h'
  exact (lt_irrefl b) (h ⟨b.val, by omega⟩ h')

theorem monotone_cut (f : ⦋m⦌ ⟶ ⦋n⦌) : Monotone (cut f) := by
  intro i i' h
  exact level_le.mpr fun j hj ↦ (lt_cut f i' j).mpr (((lt_cut f i j).mp hj).trans_le h)

/-- The map of levels associated to a simplicial operator on lines. -/
def action (f : ⦋m⦌ ⟶ ⦋n⦌) : ⦋n + 1⦌ ⟶ ⦋m + 1⦌ :=
  Hom.mk ⟨cut f, monotone_cut f⟩

theorem action_id (n : ℕ) : action (𝟙 ⦋n⦌) = 𝟙 ⦋n + 1⦌ := by
  refine ConcreteCategory.hom_ext _ _ fun i ↦ toMk₁_injective ?_
  change toMk₁ (cut _ i) = toMk₁ i
  rw [toMk₁_cut, Category.id_comp]

theorem action_comp (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋n⦌ ⟶ ⦋k⦌) :
    action (f ≫ g) = action g ≫ action f := by
  refine ConcreteCategory.hom_ext _ _ fun i ↦ toMk₁_injective ?_
  change toMk₁ (cut (f ≫ g) i) = toMk₁ (cut f (cut g i))
  rw [toMk₁_cut, toMk₁_cut, toMk₁_cut, Category.assoc]

/-- The interval representation `ir` of Observation 3.1.7. -/
def ir : SimplexCategoryᵒᵖ ⥤ SimplexCategory where
  obj x := ⦋x.unop.len + 1⦌
  map f := action f.unop
  map_id x := action_id x.unop.len
  map_comp f g := action_comp g.unop f.unop

private theorem line_le {a b : Fin (k + 1)}
    (h : ∀ i : Fin (k + 2), b.castSucc < i → a.castSucc < i) : a ≤ b :=
  Fin.succ_le_succ_iff.mp (Fin.castSucc_lt_iff_succ_le.mp (h b.succ b.castSucc_lt_succ))

theorem action_injective :
    Function.Injective (action (m := m) (n := n)) := by
  intro f g e
  refine ConcreteCategory.hom_ext _ _ fun j ↦ ?_
  have h (i : Fin (n + 2)) : cut f i = cut g i := congr_toOrderHom_apply e i
  change f.toOrderHom j = g.toOrderHom j
  apply le_antisymm
  · apply line_le
    intro i hi
    rwa [← lt_cut, h, lt_cut]
  · apply line_le
    intro i hi
    rwa [← lt_cut, ← h, lt_cut]

instance faithful : ir.Faithful where
  map_injective h := Quiver.Hom.unop_inj (action_injective h)

theorem endpoints (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (action f).toOrderHom 0 = 0 ∧
    (action f).toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1) := by
  change cut f 0 = 0 ∧ cut f (Fin.last (n + 1)) = Fin.last (m + 1)
  constructor
  · refine le_antisymm (level_le.mpr fun j hj ↦ ?_) (Fin.zero_le _)
    exact ((Fin.not_lt_zero _) ((lt_cut f 0 j).mp hj)).elim
  · refine le_antisymm (Fin.le_last _) (level_le.mpr fun j _ ↦ ?_)
    exact (lt_cut f _ j).mpr (Fin.castSucc_lt_last _)

/-- The strict intervals are exactly the image. Recover the line at `j`
by counting the levels mapping strictly below `j.succ` and subtracting one. -/
theorem image_iff (g : ⦋n + 1⦌ ⟶ ⦋m + 1⦌) :
    (∃ f : ⦋m⦌ ⟶ ⦋n⦌, action f = g) ↔
    g.toOrderHom 0 = 0 ∧ g.toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1) := by
  refine ⟨by rintro ⟨f, rfl⟩; exact endpoints f, ?_⟩
  rintro ⟨h₀, h₁⟩
  have pos (j : Fin (m + 1)) : (0 : Fin (n + 2)).castSucc < cut g j.castSucc.succ := by
    rw [lt_cut, h₀]
    exact Fin.castSucc_lt_iff_succ_le.mpr (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
  have top (j : Fin (m + 1)) : cut g j.castSucc.succ ≤ (Fin.last (n + 1)).castSucc := by
    rw [← not_lt, lt_cut, h₁, Fin.castSucc_lt_iff_succ_le, Fin.succ_le_succ_iff]
    exact fun h ↦ (Fin.castSucc_lt_last j).not_ge h
  let a (j : Fin (m + 1)) : Fin (n + 1) :=
    ⟨(cut g j.castSucc.succ).val - 1, by
      have h : (cut g j.castSucc.succ).val ≤ n + 1 := top j
      omega⟩
  have spec (i : Fin (n + 2)) (j : Fin (m + 1)) :
      (a j).castSucc < i ↔ j.castSucc < g.toOrderHom i := by
    rw [← not_le, ← not_le (b := j.castSucc), ← Fin.succ_le_succ_iff (a := g.toOrderHom i),
      ← Fin.castSucc_lt_iff_succ_le (i := g.toOrderHom i), ← lt_cut]
    have h : 0 < (cut g j.castSucc.succ).val := pos j
    change ¬ i.val ≤ (cut g j.castSucc.succ).val - 1 ↔ ¬ i.val < (cut g j.castSucc.succ).val
    omega
  have ha : Monotone a := by
    intro j l hj
    refine line_le fun i hi ↦ (spec i j).mpr ?_
    exact lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr hj) ((spec i l).mp hi)
  let f : ⦋m⦌ ⟶ ⦋n⦌ := Hom.mk ⟨a, ha⟩
  refine ⟨f, ConcreteCategory.hom_ext _ _ fun i ↦ ?_⟩
  change cut f i = g.toOrderHom i
  exact le_antisymm
    (level_le.mpr fun j hj ↦ (spec i j).mp ((lt_cut f i j).mp hj))
    (level_le.mpr fun j hj ↦ (lt_cut f i j).mpr ((spec i j).mpr hj))

/-- Removing line `j` coalesces levels `j` and `j+1`. -/
theorem ir_δ (j : Fin (n + 2)) : ir.map (δ j).op = σ j := by
  change action (δ j) = σ j
  refine ConcreteCategory.hom_ext _ _ fun i ↦ toMk₁_injective ?_
  change toMk₁ (cut (δ j) i) = toMk₁ (j.predAbove i)
  rw [toMk₁_cut]
  rcases le_or_gt i j.castSucc with h | h
  · rw [δ_comp_toMk₁_of_le _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
  · rw [δ_comp_toMk₁_of_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]

/-- Doubling line `j` inserts level `j+1`. -/
theorem ir_σ (j : Fin (n + 1)) : ir.map (σ j).op = δ j.castSucc.succ := by
  change action (σ j) = δ j.castSucc.succ
  refine ConcreteCategory.hom_ext _ _ fun i ↦ toMk₁_injective ?_
  change toMk₁ (cut (σ j) i) = toMk₁ (j.castSucc.succ.succAbove i)
  rw [toMk₁_cut]
  rcases le_or_gt i j.castSucc with h | h
  · rw [σ_comp_toMk₁_of_le _ _ h, Fin.succAbove_of_succ_le _ _ (Fin.succ_le_succ_iff.mpr h)]
  · rw [σ_comp_toMk₁_of_lt _ _ h, Fin.succAbove_of_lt_succ _ _ (Fin.succ_lt_succ_iff.mpr h)]

end

end LeanFormalizations.WalkingAdjunction.Interval
