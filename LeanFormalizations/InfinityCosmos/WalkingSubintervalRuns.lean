module

public import LeanFormalizations.InfinityCosmos.WalkingSquiggleAction
public import Mathlib.Data.List.Defs
import Mathlib.Data.List.Induction

/-!
# Restriction of squiggles to consecutive lines

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Proposition 3.2.2, pp. 824–825. For the two faces in the Segal map, and more
generally for any subinterval, clip the levels and keep one copy of each
maximal run. The proof uses that coincidences can occur only at an extreme.
It does not apply to faces that omit an internal line.
-/

public section

open SimplexCategory
open scoped Simplicial

namespace LeanFormalizations.WalkingAdjunction

open PairReduction Sign

variable {n l j : ℕ} {s t : Sign}

/-- Retain lines j through j+l, including both ends. -/
@[expose] def clip (j l : ℕ) (x : Fin (n + 2)) : Fin (l + 2) :=
  ⟨min (x.val - j) (l + 1), by omega⟩

theorem cut_subinterval (h : j + l ≤ n) :
    Interval.cut (subinterval j l h) = clip (n := n) j l := by
  funext x
  let y := Interval.cut (subinterval j l h) x
  have e (k : Fin (l + 1)) : k.val < y.val ↔ k.val + j < x.val :=
    Interval.lt_cut (subinterval j l h) x k
  change y = clip j l x
  apply Fin.ext
  simp only [clip]
  by_contra ne
  rcases lt_or_gt_of_ne ne with low | high
  · have := e ⟨y.val, by omega⟩
    simp only at this
    omega
  · have := e ⟨min (x.val - j) (l + 1), by omega⟩
    simp only at this
    omega

private theorem plateau {x y : Fin (n + 2)} (h : turn s x y)
    (e : clip j l x = clip j l y) : ∃ r, clip j l x = level l r := by
  by_cases hz : (clip j l x).val = 0
  · exact ⟨minus, Fin.ext hz⟩
  refine ⟨plus, Fin.ext ?_⟩
  cases s <;> simp only [turn, Fin.lt_def, Fin.ext_iff, clip, level, Fin.val_last] at * <;> omega

private theorem follows {x y : Fin (n + 2)} (h : turn (flip s) x y) (e : clip j l x = level l s) :
    clip j l y = level l s := by
  apply Fin.ext
  cases s <;> simp only [turn, flip, Fin.lt_def, Fin.ext_iff, clip, level,
    Fin.val_zero, Fin.val_last] at * <;> omega

private theorem start_next {x y : Fin (n + 2)} (h : turn s x y)
    (e : clip j l x ≠ clip j l y) (r : Sign) (hr : clip j l y = level l r) :
    flip s = r := by
  cases s <;> cases r <;> simp only [turn, flip, Fin.lt_def, ne_eq, Fin.ext_iff, clip,
    level, Fin.val_zero, Fin.val_last] at * <;> omega

private theorem keep_head (x : Fin (l + 2)) (xs : List (Fin (l + 2))) :
    ∃ zs, xs.destutter' (· ≠ ·) x = x :: zs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    rw [List.destutter']
    split
    · exact ⟨_, rfl⟩
    · exact ih

private theorem prepend {x y : Fin (l + 2)} {ys : List (Fin (l + 2))}
    (hne : x ≠ y) (ih : reduce (y :: ys) = ys.destutter' (· ≠ ·) y) :
    reduce (x :: y :: ys) = (y :: ys).destutter' (· ≠ ·) x := by
  obtain ⟨zs, e⟩ := keep_head y ys
  rw [reduce, ih, List.destutter', ite_eq_left hne, e, push, ite_eq_right hne]

private theorem runs {x : Fin (n + 2)} {xs : List (Fin (n + 2))}
    (h : Alternates s x xs)
    (start : ∀ r, clip j l x = level l r → s = r)
    (stop : clip j l ((x :: xs).getLast (by simp)) = level l (phase s xs.length)) :
    reduce (clip j l x :: xs.map (clip j l)) =
      (xs.map (clip j l)).destutter' (· ≠ ·) (clip j l x) := by
  induction xs using List.twoStepInduction generalizing s x with
  | nil => rfl
  | singleton y =>
    rw [Alternates] at h
    have ne : clip j l x ≠ clip j l y := by
      intro e
      have eq : s = flip s := start _ (e.trans stop)
      cases s <;> contradiction
    exact prepend (ys := []) ne rfl
  | cons_cons y z ys ih ih' =>
    rw [Alternates, Alternates] at h
    by_cases e : clip j l x = clip j l y
    · -- A repeated start must be extreme. A third equal level is forced,
      -- so deleting two copies has the same effect as retaining just the third.
      obtain ⟨r, he⟩ := plateau h.1 e
      have er := start r he
      subst r
      have hz := follows h.2.1 (e.symm.trans he)
      have same : clip j l x = clip j l z := he.trans hz.symm
      have hs : ∀ r, clip j l z = level l r → s = r :=
        fun r hr ↦ start r (same.trans hr)
      have twice : flip (flip s) = s := by cases s <;> rfl
      rw [twice] at h
      simp only [List.length_cons, phase, twice] at stop
      have reduced := ih h.2.2 hs stop
      rw [List.map_cons, List.map_cons, ← e, same,
        Step.reduce_eq (.cancel _ _), reduced, List.destutter', ite_eq_right (not_not.mpr rfl),
        List.destutter', ite_eq_right (not_not.mpr rfl)]
    · exact prepend e (ih' z h.2 (start_next h.1 e) stop)

/-- The actual subinterval action keeps one copy of each maximal run after clipping. -/
theorem Arrow.word_subinterval (a : Arrow n s t) (h : j + l ≤ n) :
    (a.act (subinterval j l h)).word = (a.word.map (clip j l)).destutter (· ≠ ·) := by
  have he (r : Sign) : clip (n := n) j l (level n r) = level l r := by
    rw [← cut_subinterval h]
    cases r
    · exact (Interval.endpoints (subinterval j l h)).1
    · exact (Interval.endpoints (subinterval j l h)).2
  rw [Arrow.word_act, cut_subinterval]
  apply runs a.strict
  · intro r e
    exact level_injective l ((he t).symm.trans e)
  · rw [a.last, he, show phase t a.tail.length = s from a.orientation]

/-- The two restrictions used in the strict Segal comparison, overlapping at line n. -/
theorem Arrow.segal_words {m : ℕ} (a : Arrow (n + m) s t) :
    (a.act (subinterval 0 n (by omega))).word =
      (a.word.map (clip 0 n)).destutter (· ≠ ·) ∧
    (a.act (subinterval n m (by omega))).word =
      (a.word.map (clip n m)).destutter (· ≠ ·) :=
  ⟨a.word_subinterval _, a.word_subinterval _⟩

end LeanFormalizations.WalkingAdjunction
