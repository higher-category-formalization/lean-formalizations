module

import LeanFormalizations.InfinityCosmos.WalkingSquiggleAction

open CategoryTheory SimplexCategory
open scoped Simplicial

namespace LeanFormalizations.WalkingSquiggleActionTests

open WalkingAdjunction Sign

private def wave : Arrow 2 minus plus :=
  ⟨[1, 2, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

private def loop : Arrow 1 minus minus :=
  ⟨[1, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

private theorem face {n : ℕ} (i : Fin (n + 2)) :
    Interval.cut (δ i) = i.predAbove :=
  funext fun j ↦ congr_toOrderHom_apply (Interval.ir_δ i) j

private theorem degeneracy {n : ℕ} (i : Fin (n + 1)) :
    Interval.cut (σ i) = i.castSucc.succ.succAbove :=
  funext fun j ↦ congr_toOrderHom_apply (Interval.ir_σ i) j

theorem collapse : (wave.act (δ 1)).word = [2, 0] := by
  rw [Arrow.word_act, face]
  decide

theorem singleton : loop.act (δ 0) = Arrow.identity 0 minus := by
  apply Arrow.word_injective
  rw [Arrow.word_act, face]
  decide

theorem insert : (wave.act (σ 0)).word = [4, 2, 3, 0] := by
  rw [Arrow.word_act, degeneracy]
  decide

theorem successive :
    (wave.act (δ (0 : Fin 2) ≫ δ (1 : Fin 3))).word = [1, 0] := by
  rw [← Arrow.act_comp, Arrow.word_act, Arrow.word_act, face, face]
  decide

theorem glue : ((loop.comp loop).act (δ 0)).word = [0] := by
  rw [Arrow.comp_act, singleton]
  rfl

theorem bundled {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {X Y : Stage n} (a : X ⟶ Y) :
    ((reindex f).obj X).sign = X.sign ∧
      Arrow.word ((reindex f).map a) = PairReduction.reduce ((Arrow.word a).map (Interval.cut f)) :=
  ⟨rfl, Arrow.word_act a f⟩

theorem functorial {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {X Y Z : Stage n}
    (a : X ⟶ Y) (b : Y ⟶ Z) :
    Arrow.word ((reindex f).map (a ≫ b)) =
      (Arrow.word ((reindex f).map b)).dropLast ++ Arrow.word ((reindex f).map a) := by
  rw [Functor.map_comp]
  exact Arrow.word_comp _ _

end LeanFormalizations.WalkingSquiggleActionTests
