module

import LeanFormalizations.InfinityCosmos.WalkingVertexCrossings

open CategoryTheory SimplexCategory
open scoped Simplicial

namespace LeanFormalizations.WalkingVertexCrossingsTests

open WalkingAdjunction Sign

-- The 4-arrow of (3.1.6) and the five vertices drawn on p. 821.
private def sample : Arrow 4 minus minus :=
  ⟨[2, 1, 4, 1, 3, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

private def loop : Arrow 0 minus minus :=
  ⟨[1, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

private noncomputable def atLine (j : Fin 5) :=
  sample.act (SimplexCategory.const ⦋0⦌ ⦋4⦌ j)

theorem five_vertices :
    atLine 0 = loop ∧ atLine 1 = (loop.comp loop).comp loop ∧
    atLine 2 = loop.comp loop ∧ atLine 3 = loop ∧ atLine 4 = Arrow.identity 0 minus := by
  unfold atLine
  simp only [Arrow.vertex_eq_iff]
  decide

theorem widths :
    [atLine 0, atLine 1, atLine 2, atLine 3, atLine 4].map Arrow.width = [2, 6, 4, 2, 0] := by
  simp only [atLine, List.map_cons, List.map_nil, Arrow.width_vertex]
  decide

private def descending : Arrow 2 plus minus :=
  ⟨[3], by simp [Alternates, turn, level], rfl⟩

theorem odd (j : Fin 3) :
    (descending.act (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)).width = 1 := by
  rw [Arrow.width_vertex]
  exact (by decide : ∀ i : Fin 3, crossings i (level 2 minus) descending.tail = 1) j

theorem bundled {n : ℕ} {x y : Stage n} (a : x ⟶ y) (j : Fin (n + 1)) :
    Arrow.width ((reindex (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)).map a) =
      crossings j (level n y.sign) (Arrow.tail a) := Arrow.width_vertex a j

end LeanFormalizations.WalkingVertexCrossingsTests
