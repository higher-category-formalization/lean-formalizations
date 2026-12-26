module

import LeanFormalizations.InfinityCosmos.WalkingDegeneracyImage

open CategoryTheory SimplexCategory
open scoped Simplicial

namespace LeanFormalizations.WalkingDegeneracyImageTests

open WalkingAdjunction Sign

private def peak : Arrow 1 minus minus :=
  ⟨[1, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

private def gap : Arrow 2 minus minus :=
  ⟨[2, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

private def wave : Arrow 2 minus plus :=
  ⟨[1, 2, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

theorem extremes : peak.act (σ 0) = gap ∧ (peak.act (σ 1)).word = [0, 1, 0] := by
  constructor
  · apply Arrow.word_injective
    rw [Arrow.word_sigma]
    decide
  · rw [Arrow.word_sigma]
    decide

theorem only_first :
    (∃! b : Arrow 1 minus minus, b.act (σ 0) = gap) ∧
    gap ∉ Set.range (fun b : Arrow 1 minus minus ↦ b.act (σ 1)) := by
  rw [Arrow.existsUnique_sigma_iff, Arrow.range_sigma_iff]
  decide

theorem full_support (i : Fin 2) :
    wave ∉ Set.range (fun b : Arrow 1 minus plus ↦ b.act (σ i)) := by
  rw [Arrow.range_sigma_iff]
  exact (by decide : ∀ j : Fin 2, ¬ j.castSucc.succ ∉ wave.word) i

theorem stage {n : ℕ} {X Y : Stage n} (a : X ⟶ Y) (i : Fin (n + 1)) :
    Arrow.width ((reindex (σ i)).map a) = Arrow.width a ∧
    ∀ (r : Sign) (k : ℕ),
      ((Arrow.word ((reindex (σ i)).map a))[k]? = some (level (n + 1) r) ↔
        (Arrow.word a)[k]? = some (level n r)) :=
  ⟨Arrow.width_sigma a i, Arrow.sign_sigma a i⟩

end LeanFormalizations.WalkingDegeneracyImageTests
