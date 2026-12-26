module

public import Mathlib.Logic.Relation

/-!
# Matched-pair reductions for the walking adjunction

In Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of
monads*, Definition 3.1.8, substitution on the levels of a squiggle can
create equal neighbors. Deleting such a pair can create another match.
We prove termination and order independence on arbitrary words, and the
composition law for successive substitutions. Endpoint and orientation
conditions on genuine arrows are separate from this word calculation.
-/

@[expose] public section

namespace LeanFormalizations.WalkingAdjunction.PairReduction

open Relation

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Delete any adjacent equal pair, including under an arbitrary prefix. -/
inductive Step : List α → List α → Prop
  | cancel (a : α) (xs : List α) : Step (a :: a :: xs) xs
  | cons (a : α) {xs ys : List α} : Step xs ys → Step (a :: xs) (a :: ys)

/-- No matched pair remains. -/
def Normal (xs : List α) : Prop := ∀ ys, ¬ Step xs ys

variable {xs ys : List α}

theorem Step.length (h : Step xs ys) : xs.length = ys.length + 2 := by
  induction h with
  | cancel => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- Every choice of the next deletion decreases the same measure. -/
theorem terminating : WellFounded (fun xs ys : List α ↦ Step ys xs) := by
  refine Subrelation.wf ?_ (measure (@List.length α)).wf
  intro xs ys h
  change xs.length < ys.length
  rw [h.length]
  omega

theorem Normal.tail {a : α} (h : Normal (a :: xs)) : Normal xs :=
  fun _ e ↦ h _ (.cons a e)

theorem normal_cons_iff (a b : α) (xs : List α) :
    Normal (a :: b :: xs) ↔ a ≠ b ∧ Normal (b :: xs) := by
  refine ⟨fun h ↦ ⟨fun e ↦ ?_, h.tail⟩, ?_⟩
  · subst b
    exact h _ (.cancel a xs)
  · rintro ⟨hne, h⟩ ys e
    cases e with
    | cancel => exact hne rfl
    | cons _ step => exact h _ step

theorem Step.map (f : α → β) (h : Step xs ys) : Step (xs.map f) (ys.map f) := by
  induction h with
  | cancel => exact .cancel _ _
  | cons _ _ ih => exact .cons _ ih

theorem map_steps (f : α → β) (h : ReflTransGen Step xs ys) :
    ReflTransGen Step (xs.map f) (ys.map f) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (e.map f)

variable [DecidableEq α]

/-- Insert one letter into an already reduced suffix, canceling if possible. -/
def push (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if a = b then bs else a :: b :: bs

/-- Reduce from the right, using the reduced suffix as a stack. -/
def reduce : List α → List α
  | [] => []
  | a :: as => push a (reduce as)

theorem Normal.push_eq {a : α} (h : Normal (a :: xs)) : push a xs = a :: xs := by
  cases xs with
  | nil => rfl
  | cons b bs => exact ite_eq_right ((normal_cons_iff _ _ _).mp h).1

theorem Normal.push_normal (a : α) (h : Normal xs) : Normal (push a xs) := by
  cases xs with
  | nil =>
    intro ys e
    cases e with
    | cons _ step => cases step
  | cons b bs =>
    by_cases e : a = b
    · rw [push, ite_eq_left e]
      exact h.tail
    · rw [push, ite_eq_right e, normal_cons_iff]
      exact ⟨e, h⟩

theorem Normal.push_push (a : α) (h : Normal xs) : push a (push a xs) = xs := by
  cases xs with
  | nil => simp [push]
  | cons b bs =>
    by_cases e : a = b
    · subst b
      rw [show push a (a :: bs) = bs by simp [push], h.push_eq]
    · simp [push, e]

theorem normal_reduce (xs : List α) : Normal (reduce xs) := by
  induction xs with
  | nil => exact fun _ e ↦ by cases e
  | cons a as ih => exact ih.push_normal a

theorem Normal.reduce_eq (h : Normal xs) : reduce xs = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [reduce, ih h.tail, h.push_eq]

theorem Step.reduce_eq (h : Step xs ys) : reduce xs = reduce ys := by
  induction h with
  | cancel a as => exact (normal_reduce as).push_push a
  | cons a _ ih => exact congrArg (push a) ih

theorem reduce_eq_of_steps (h : ReflTransGen Step xs ys) : reduce xs = reduce ys := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans e.reduce_eq

omit [DecidableEq α] in
theorem cons_steps (a : α) (h : ReflTransGen Step xs ys) :
    ReflTransGen Step (a :: xs) (a :: ys) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (.cons a e)

theorem steps_reduce (xs : List α) : ReflTransGen Step xs (reduce xs) := by
  induction xs with
  | nil => exact .refl
  | cons a as ih =>
    refine (cons_steps a ih).trans ?_
    rw [reduce]
    cases reduce as with
    | nil => exact .refl
    | cons b bs =>
      by_cases e : a = b
      · subst b
        rw [push, ite_eq_left rfl]
        exact .single (.cancel _ _)
      · rw [push, ite_eq_right e]

/-- Every intermediate word reduces to the same canonical result. -/
theorem complete (h : ReflTransGen Step xs ys) : ReflTransGen Step ys (reduce xs) := by
  rw [reduce_eq_of_steps h]
  exact steps_reduce ys

/-- A maximal finite reduction ends at exactly the computed word. -/
theorem unique_normal (xs ys : List α) :
    ReflTransGen Step xs ys ∧ Normal ys ↔ ys = reduce xs := by
  refine ⟨fun ⟨h, n⟩ ↦ (n.reduce_eq.symm.trans (reduce_eq_of_steps h).symm), ?_⟩
  rintro rfl
  exact ⟨steps_reduce _, normal_reduce _⟩

/-- Substitution respects earlier cancellations, even when it creates new ones. -/
theorem reduce_map_reduce [DecidableEq β] (f : α → β) (xs : List α) :
    reduce ((reduce xs).map f) = reduce (xs.map f) :=
  (reduce_eq_of_steps (map_steps f (steps_reduce xs))).symm

omit [DecidableEq α] in
/-- Word-level composition for the two steps of Definition 3.1.8. -/
theorem substitution [DecidableEq β] [DecidableEq γ] (f : α → β) (g : β → γ)
    (xs : List α) :
    reduce ((reduce (xs.map f)).map g) = reduce (xs.map (g ∘ f)) := by
  rw [reduce_map_reduce, List.map_map]

end LeanFormalizations.WalkingAdjunction.PairReduction
