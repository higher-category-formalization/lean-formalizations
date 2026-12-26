module

import LeanFormalizations.InfinityCosmos.WalkingIntervalRepresentation

open CategoryTheory SimplexCategory Opposite
open scoped Simplicial

namespace LeanFormalizations.WalkingIntervalRepresentationTests

open WalkingAdjunction.Interval

theorem smallest : ir.map (𝟙 (op ⦋0⦌)) = 𝟙 ⦋1⦌ :=
  ir.map_id _

theorem insert : ir.map (σ (0 : Fin 1)).op = δ (1 : Fin 3) :=
  ir_σ 0

theorem collapse : ir.map (δ (1 : Fin 2)).op = σ (1 : Fin 2) :=
  ir_δ 1

theorem composite {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ir.map ((δ i ≫ σ j).op) = δ j.castSucc.succ ≫ σ i := by
  rw [op_comp, Functor.map_comp, ir_δ, ir_σ]
  rfl

theorem recover {n m : ℕ} (g : ⦋n + 1⦌ ⟶ ⦋m + 1⦌)
    (a : g.toOrderHom 0 = 0)
    (b : g.toOrderHom (Fin.last (n + 1)) = Fin.last (m + 1)) :
    ∃! f : ⦋m⦌ ⟶ ⦋n⦌, ir.map f.op = g := by
  obtain ⟨f, h⟩ := (image_iff g).mpr ⟨a, b⟩
  exact ⟨f, h, fun _ e ↦ action_injective (e.trans h.symm)⟩

theorem excludeTop :
    ¬ ∃ f : ⦋0⦌ ⟶ ⦋0⦌, action f = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by
  rw [image_iff]
  decide

theorem excludeBottom :
    ¬ ∃ f : ⦋0⦌ ⟶ ⦋0⦌, action f = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
  rw [image_iff]
  decide

end LeanFormalizations.WalkingIntervalRepresentationTests
