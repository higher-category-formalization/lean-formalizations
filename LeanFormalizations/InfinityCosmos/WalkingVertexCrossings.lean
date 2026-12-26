module

public import LeanFormalizations.InfinityCosmos.WalkingSquiggleAction

/-!
# Vertices of the walking adjunction

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Observation 3.1.9. A crossing of line j is an adjacent pair of levels on
opposite sides of the line. After projecting to one line, give each letter
weight +1 or −1 according to whether it agrees with the alternating sign.
Equal adjacent letters cancel in this sum. On the reduced word each letter
has weight +1.
-/

@[expose] public section

open SimplexCategory
open scoped Simplicial

namespace LeanFormalizations.WalkingAdjunction

open Sign PairReduction

variable {n : ℕ} {s t : Sign}

/-- The two directions of crossing line j are counted equally. -/
def crossings (j : Fin (n + 1)) (x : Fin (n + 2)) : List (Fin (n + 2)) → ℕ
  | [] => 0
  | y :: ys =>
    (if x ≤ j.castSucc ∧ j.castSucc < y ∨ y ≤ j.castSucc ∧ j.castSucc < x then 1 else 0) +
      crossings j y ys

private def bonus (s : Sign) (x : Fin 2) : ℤ :=
  if x = level 0 s then 1 else 0

private def score (s : Sign) : List (Fin 2) → ℤ
  | [] => 0
  | x :: xs => 2 * bonus s x - 1 + score (flip s) xs

private theorem opposite (s : Sign) (x : Fin 2) : bonus s x + bonus (flip s) x = 1 := by
  cases s
  · exact (by decide : ∀ y : Fin 2, bonus minus y + bonus plus y = 1) x
  · exact (by decide : ∀ y : Fin 2, bonus plus y + bonus minus y = 1) x

private theorem score_step {xs ys : List (Fin 2)} (e : Step xs ys) (s : Sign) :
    score s xs = score s ys := by
  induction e generalizing s with
  | cancel x xs =>
    rw [score, score, show flip (flip s) = s by cases s <;> rfl]
    have := opposite s x
    omega
  | cons x _ ih => rw [score, score, ih]

private theorem score_reduce (s : Sign) (xs : List (Fin 2)) :
    score s (reduce xs) = score s xs := by
  suffices ∀ ys, Relation.ReflTransGen Step xs ys → score s ys = score s xs from
    this _ (steps_reduce xs)
  intro ys h
  induction h with
  | refl => rfl
  | tail _ step ih => exact (score_step step s).symm.trans ih

private noncomputable abbrev project (j : Fin (n + 1)) :=
  Interval.cut (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)

private theorem side (j : Fin (n + 1)) (x : Fin (n + 2)) :
    0 < project j x ↔ j.castSucc < x :=
  Interval.lt_cut (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) x 0

private theorem extreme (j : Fin (n + 1)) (s : Sign) :
    bonus s (project j (level n s)) = 1 := by
  have e : project j (level n s) = level 0 s := by
    cases s
    · exact (Interval.endpoints (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)).1
    · exact (Interval.endpoints (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)).2
  simp [bonus, e]

private theorem count_step (j : Fin (n + 1)) {x y : Fin (n + 2)} (h : turn s x y) :
    bonus s (project j x) + bonus (flip s) (project j y) = 1 +
      (if x ≤ j.castSucc ∧ j.castSucc < y ∨ y ≤ j.castSucc ∧ j.castSucc < x then 1 else 0) := by
  have hx := side j x
  have hy := side j y
  cases s <;> simp only [turn, bonus, flip, level, Fin.ext_iff, Fin.lt_def,
    Fin.le_def, Fin.val_zero, Fin.val_last] at * <;>
    split_ifs <;> omega

private theorem projected_score (j : Fin (n + 1)) {x : Fin (n + 2)} {xs : List (Fin (n + 2))}
    (h : Alternates s x xs) (last : (x :: xs).getLast (by simp) = level n t)
    (p : phase s xs.length = t) :
    score s ((x :: xs).map (project j)) = crossings j x xs + bonus s (project j x) := by
  induction xs generalizing x s with
  | nil =>
    change x = level n t at last
    change s = t at p
    subst x s
    simp [score, crossings, extreme]
  | cons y ys ih =>
    rw [Alternates] at h
    have k := ih h.2 last p
    have step := count_step j h.1
    rw [List.map_cons, score, k, crossings]
    split_ifs at * <;> omega

private theorem forced {y : Fin 2} (h : turn s (level 0 s) y) : y = level 0 (flip s) := by
  cases s <;> simp only [turn, level, flip, Fin.lt_def, Fin.ext_iff, Fin.val_zero,
    Fin.val_last] at * <;> omega

private theorem zero_score {xs : List (Fin 2)} (h : Alternates s (level 0 s) xs) :
    score s (level 0 s :: xs) = (xs.length : ℤ) + 1 := by
  induction xs generalizing s with
  | nil => simp [score, bonus]
  | cons y ys ih =>
    rw [Alternates] at h
    obtain rfl := forced h.1
    rw [score, ih h.2]
    simp [bonus]
    omega

private theorem same_tail {xs ys : List (Fin 2)} (h : Alternates s (level 0 s) xs)
    (k : Alternates s (level 0 s) ys) (e : xs.length = ys.length) : xs = ys := by
  induction xs generalizing s ys with
  | nil => simpa using e.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at e
    | cons y ys =>
      rw [Alternates] at h k
      obtain rfl := forced h.1
      obtain rfl := forced k.1
      exact congrArg (_ :: ·) (ih h.2 k.2 (Nat.succ.inj e))

namespace Arrow

/-- A 0-arrow with prescribed endpoints is determined by its width. -/
theorem width_injective : Function.Injective (width (n := 0) (s := s) (t := t)) :=
  fun a b e ↦ Arrow.ext (same_tail a.strict b.strict e)

/-- The width of the actual jth vertex is the number of crossings of line j. -/
theorem width_vertex (a : Arrow n s t) (j : Fin (n + 1)) :
    (a.act (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)).width = crossings j (level n t) a.tail := by
  let b := a.act (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)
  have h : score t b.word = (b.width : ℤ) + 1 := zero_score b.strict
  have e : b.word = reduce (a.word.map (project j)) := word_act _ _
  rw [e, score_reduce, word, projected_score j a.strict a.last a.orientation, extreme] at h
  change b.width = _
  omega

theorem vertex_eq_iff (a : Arrow n s t) (j : Fin (n + 1)) (b : Arrow 0 s t) :
    a.act (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) = b ↔ crossings j (level n t) a.tail = b.width :=
  (width_injective.eq_iff).symm.trans (by rw [width_vertex])

end Arrow

end LeanFormalizations.WalkingAdjunction
