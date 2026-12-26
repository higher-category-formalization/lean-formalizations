module

import LeanFormalizations.InfinityCosmos.WalkingSubintervalRuns

open CategoryTheory SimplexCategory
open scoped Simplicial

namespace LeanFormalizations.WalkingSubintervalRunsTests

open WalkingAdjunction Sign

-- The splice in (3.2.4), p. 825, with − = 0 and + = 5.
private def splice : Arrow 4 plus plus :=
  ⟨[3, 4, 1, 2, 0, 4, 2, 4, 3, 5, 1, 2, 1, 5],
    by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

theorem both_faces :
    (splice.act (subinterval 0 2 (by decide))).word = [3, 1, 2, 0, 3, 2, 3, 1, 2, 1, 3] ∧
    (splice.act (subinterval 2 2 (by decide))).word = [3, 1, 2, 0, 2, 0, 2, 1, 3, 0, 3] := by
  obtain ⟨left, right⟩ := Arrow.segal_words (n := 2) (m := 2) splice
  rw [left, right]
  decide

theorem common_line :
    (splice.act (subinterval 2 0 (by decide))).word = [1, 0, 1, 0, 1, 0, 1] := by
  rw [Arrow.word_subinterval]
  decide

theorem singleton :
    ((Arrow.identity 4 plus).act (subinterval 1 2 (by decide))).word = [3] := by
  rw [Arrow.word_subinterval]
  decide

private def wave : Arrow 2 minus plus :=
  ⟨[1, 2, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

-- Omitting the middle line gives a run of even length at an internal level.
theorem inner_face :
    let f := δ (1 : Fin 3)
    (wave.act f).word = [2, 0] ∧
      (wave.word.map (Interval.cut f)).destutter (· ≠ ·) = [2, 1, 0] := by
  have e : Interval.cut (δ (1 : Fin 3)) = (1 : Fin 3).predAbove :=
    funext fun j ↦ congr_toOrderHom_apply (Interval.ir_δ _) j
  dsimp only
  rw [Arrow.word_act, e]
  decide

end LeanFormalizations.WalkingSubintervalRunsTests
