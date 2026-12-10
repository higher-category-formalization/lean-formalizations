module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Fin.Basic

/-!
# Cuts of maps into finite ordered sums

For the ordered sum in HTT Definition 1.2.8.1, the inverse image of the
left block is an initial segment. This gives the degreewise factorization
used to compute simplicial joins, including the empty ordinal.
-/

public section

namespace LeanFormalizations.Quasicategories.OrdinalSum

variable {r a b : ℕ}

private theorem exists_cut_bound (f : Fin r →o Fin (a + b)) :
    ∃ c : ℕ, c ≤ r ∧ ∀ i : Fin r, c ≤ i.val → a ≤ (f i).val :=
  ⟨r, le_rfl, fun i h ↦ (Nat.not_le_of_lt i.isLt h).elim⟩

/-- The first input in the right block, or the length of the input ordinal if
every input lands in the left block. -/
noncomputable def cut (f : Fin r →o Fin (a + b)) : Fin (r + 1) := by
  classical
  exact ⟨Nat.find (exists_cut_bound f), Nat.lt_succ_of_le (Nat.find_spec (exists_cut_bound f)).1⟩

/-- Exactly the inputs before the cut map into the left block. -/
theorem cut_spec (f : Fin r →o Fin (a + b)) (i : Fin r) :
    i.val < (cut f).val ↔ (f i).val < a := by
  classical
  change i.val < Nat.find (exists_cut_bound f) ↔ (f i).val < a
  constructor
  · intro hi
    by_contra! ha
    exact Nat.find_min (exists_cut_bound f) hi
      ⟨i.isLt.le, fun j hij ↦ ha.trans (show (f i).val ≤ (f j).val from f.monotone hij)⟩
  · intro hi
    by_contra! h
    exact (Nat.not_le_of_lt hi) ((Nat.find_spec (exists_cut_bound f)).2 i h)

/-- The separation of the two target blocks determines the cut uniquely. -/
theorem cut_unique (f : Fin r →o Fin (a + b)) (c : Fin (r + 1))
    (hc : ∀ i : Fin r, i.val < c.val ↔ (f i).val < a) :
    c = cut f := by
  apply Fin.ext
  have hcBound := c.isLt
  have hCutBound := (cut f).isLt
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · let i : Fin r := ⟨c.val, by omega⟩
    exact Nat.lt_irrefl c.val ((hc i).2 ((cut_spec f i).1 hlt))
  · let i : Fin r := ⟨(cut f).val, by omega⟩
    exact Nat.lt_irrefl (cut f).val ((cut_spec f i).2 ((hc i).1 hgt))

/-- A cut may include all inputs, and its length is bounded by the source length. -/
theorem cut_le (f : Fin r →o Fin (a + b)) : (cut f).val ≤ r :=
  Nat.le_of_lt_succ (cut f).isLt

/-- The restriction to the initial segment, with codomain the left factor. -/
noncomputable def leftMap (f : Fin r →o Fin (a + b)) : Fin (cut f).val →o Fin a where
  toFun i :=
    let j : Fin r := ⟨i.val, i.isLt.trans_le (cut_le f)⟩
    ⟨(f j).val, (cut_spec f j).1 i.isLt⟩
  monotone' _ _ hij := f.monotone hij

/-- The restriction to the final segment, with both indices measured after the cut. -/
noncomputable def rightMap (f : Fin r →o Fin (a + b)) :
    Fin (r - (cut f).val) →o Fin b where
  toFun i :=
    let j : Fin r := ⟨(cut f).val + i.val, by
      have hi := i.isLt
      have hc := cut_le f
      omega⟩
    have hj : (cut f).val ≤ j.val := Nat.le_add_right _ _
    have hf : a ≤ (f j).val := Nat.le_of_not_gt (fun h ↦ Nat.not_lt_of_ge hj ((cut_spec f j).2 h))
    ⟨(f j).val - a, by
      have h := (f j).isLt
      omega⟩
  monotone' i j hij := by
    change _ - a ≤ _ - a
    exact Nat.sub_le_sub_right (f.monotone (Nat.add_le_add_left hij _)) a

/-- Recombining the two restrictions along the standard block inclusions recovers
the given map on every vertex. -/
theorem recombine (f : Fin r →o Fin (a + b)) (i : Fin r) :
    Fin.addCases (Fin.castAdd b ∘ leftMap f) (Fin.natAdd a ∘ rightMap f)
      (Fin.cast (Nat.add_sub_of_le (cut_le f)).symm i) = f i := by
  generalize h : Fin.cast (Nat.add_sub_of_le (cut_le f)).symm i = j
  have he : Fin.cast (Nat.add_sub_of_le (cut_le f)) j = i := by
    rw [← h]
    rfl
  subst i
  refine Fin.addCases ?_ ?_ j
  · intro k
    rw [Fin.addCases_left]
    rfl
  · intro k
    rw [Fin.addCases_right]
    let j : Fin r := Fin.cast (Nat.add_sub_of_le (cut_le f)) (Fin.natAdd (cut f).val k)
    have hj : (cut f).val ≤ j.val := Nat.le_add_right _ _
    have hf : a ≤ (f j).val := Nat.le_of_not_gt (fun h ↦ Nat.not_lt_of_ge hj ((cut_spec f j).2 h))
    apply Fin.ext
    change a + ((f j).val - a) = (f j).val
    omega

-- The map with values [0, 0, 1, 2] crosses the cut at 3, despite a repeat.
example :
    let f : Fin 4 →o Fin (2 + 3) :=
      ⟨fun i ↦ ⟨i.val - 1, by have hi := i.isLt; omega⟩,
        fun _ _ h ↦ Nat.sub_le_sub_right h 1⟩
    cut f = (3 : Fin 5) := by
  dsimp only
  symm
  apply cut_unique
  intro i
  change i.val < 3 ↔ i.val - 1 < 2
  omega

example (f : Fin r →o Fin (a + 0)) : cut f = Fin.last r := by
  symm
  apply cut_unique
  intro i
  exact iff_of_true i.isLt (by simpa only [Nat.add_zero] using (f i).isLt)

example (f : Fin r →o Fin (0 + b)) : cut f = 0 := by
  symm
  apply cut_unique
  intro i
  exact iff_of_false (Nat.not_lt_zero _) (Nat.not_lt_zero _)

example (f : Fin 0 →o Fin (a + b)) : cut f = 0 := by
  symm
  exact cut_unique f 0 (fun i ↦ Fin.elim0 i)

end LeanFormalizations.Quasicategories.OrdinalSum
