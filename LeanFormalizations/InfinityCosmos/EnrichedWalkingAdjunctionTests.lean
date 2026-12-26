module

import LeanFormalizations.InfinityCosmos.EnrichedWalkingAdjunction

open CategoryTheory EnrichedCategory Opposite SimplexCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.EnrichedWalkingAdjunctionTests

open WalkingAdjunction Sign

private abbrev low : Adj.{u} := objects.symm minus
private abbrev high : Adj.{u} := objects.symm plus

theorem distinct : low.{u} ≠ high.{u} := fun e ↦
  (show minus ≠ plus by decide) (congrArg objects e)

private def descending : (high ⟶[SSet.{u}] low) _⦋0⦌ :=
  (arrows high low 0).symm
    (show Arrow 0 plus minus from
      ⟨[1], by simp [Alternates, turn, level], rfl⟩)

private def ascending : (low ⟶[SSet.{u}] high) _⦋0⦌ :=
  (arrows low high 0).symm
    (show Arrow 0 minus plus from
      ⟨[0], by simp [Alternates, turn, level], rfl⟩)

theorem both_orders :
    (arrows low low 0 ((eComp SSet.{u} low high low).app (op ⦋0⦌)
      (ascending, descending))).word = [0, 1, 0] ∧
    (arrows high high 0 ((eComp SSet.{u} high low high).app (op ⦋0⦌)
      (descending, ascending))).word = [1, 0, 1] := ⟨rfl, rfl⟩

-- The identity subscripts in the prose of Example 3.1.11 (p. 822) are
-- interchanged. Compute the two faces directly and compare (3.3.3), p. 827.
private def valley : (high ⟶[SSet.{u}] high) _⦋1⦌ :=
  (arrows high high 1).symm
    (show Arrow 1 plus plus from
      ⟨[1, 2], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)

private def peak : (low ⟶[SSet.{u}] low) _⦋1⦌ :=
  (arrows low low 1).symm
    (show Arrow 1 minus minus from
      ⟨[1, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)

private theorem face (i : Fin 2) : Interval.cut (δ i) = i.predAbove :=
  funext fun j ↦ congr_toOrderHom_apply (Interval.ir_δ i) j

theorem high_faces :
    (high ⟶[SSet.{u}] high).map (δ 1).op valley =
      (eId SSet.{u} high).app (op ⦋0⦌) PUnit.unit ∧
    (high ⟶[SSet.{u}] high).map (δ 0).op valley =
      (eComp SSet.{u} high low high).app (op ⦋0⦌) (descending, ascending) := by
  constructor <;> apply (arrows high high 0).injective <;> apply Arrow.word_injective <;>
    rw [word_map, face] <;> decide

theorem low_faces :
    (low ⟶[SSet.{u}] low).map (δ 1).op peak =
      (eComp SSet.{u} low high low).app (op ⦋0⦌) (ascending, descending) ∧
    (low ⟶[SSet.{u}] low).map (δ 0).op peak =
      (eId SSet.{u} low).app (op ⦋0⦌) PUnit.unit := by
  constructor <;> apply (arrows low low 0).injective <;> apply Arrow.word_injective <;>
    rw [word_map, face] <;> decide

end LeanFormalizations.EnrichedWalkingAdjunctionTests
