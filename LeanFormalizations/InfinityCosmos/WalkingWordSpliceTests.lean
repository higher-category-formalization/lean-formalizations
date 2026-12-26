module

import LeanFormalizations.InfinityCosmos.WalkingWordSplice

namespace LeanFormalizations.WalkingWordSpliceTests

open WalkingAdjunction Splice PairReduction

private def word : List (Bool ⊕ Bool) :=
  [.inl true, .inl false, .inr false, .inr true, .inl true, .inr false]

private def xs : List (Option Bool) := [some true, some false, none, some true, none]
private def ys : List (Option Bool) := [none, some false, some true, none, some false]

theorem views : left word = xs ∧ right word = ys ∧
    trace true xs = [true, false, true, false] ∧ trace false ys = [true, false, true, false] := by
  decide

theorem unique : ∃! w : List (Bool ⊕ Bool), Normal w ∧ left w = xs ∧ right w = ys := by
  apply (existsUnique_iff _ _ _ _).mpr
  · decide
  · rw [← views.1]; exact normal_project _ _
  · rw [← views.2.1]; exact normal_project _ _

theorem incompatible (w : List (Bool ⊕ Bool)) (l : left w = xs) :
    right w ≠ [none, some false] := by
  intro r
  have h := compatible w
  rw [l, r] at h
  exact (by decide : trace true xs ≠ trace false [none, some false]) h

theorem empty_word {A B : Type} [DecidableEq A] [DecidableEq B] :
    ∃! w : List (A ⊕ B), Normal w ∧ left w = [] ∧ right w = [] := by
  apply (existsUnique_iff _ _ _ _).mpr
  · rfl
  all_goals intro _ e; cases e

theorem unrestricted_collision :
    let x : List (Bool ⊕ Bool) := [.inl true]
    let y : List (Bool ⊕ Bool) := [.inl true, .inl true]
    x ≠ y ∧ left x = left y ∧ right x = right y := by decide

end LeanFormalizations.WalkingWordSpliceTests
