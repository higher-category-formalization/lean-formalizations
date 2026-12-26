module

import LeanFormalizations.InfinityCosmos.WalkingSquiggleCategory

open CategoryTheory

namespace LeanFormalizations.WalkingSquiggleCategoryTests

open WalkingAdjunction Sign

def up : Arrow 2 minus plus :=
  ⟨[1, 2, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

def down : Arrow 2 plus minus :=
  ⟨[3], by simp [Alternates, turn, level], rfl⟩

theorem asymmetric :
    (up.comp down).word = [0, 3, 1, 2, 0] ∧
    (down.comp up).word = [3, 1, 2, 0, 3] := ⟨rfl, rfl⟩

theorem degreeZero : (Arrow.identity 0 plus).word = [1] ∧
    (Arrow.identity 0 minus).word = [0] := ⟨rfl, rfl⟩

theorem coalesce {n : ℕ} {X Y Z : Stage n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Arrow.word (f ≫ g) = (Arrow.word g).dropLast ++ Arrow.word f :=
  Arrow.word_comp f g

theorem identity {n : ℕ} {X Y : Stage n} (f : X ⟶ Y) :
    Arrow.word (𝟙 X ≫ f ≫ 𝟙 Y) = Arrow.word f := by
  rw [Category.comp_id, Category.id_comp]

theorem repeated : ¬ ∃ a : Arrow 2 minus plus, a.word = [3, 1, 1, 0] := by
  rw [Arrow.exists_word_iff]
  simp [Alternates, turn, WalkingAdjunction.flip]

theorem nonalternating : ¬ ∃ a : Arrow 2 minus plus, a.word = [3, 2, 1, 0] := by
  rw [Arrow.exists_word_iff]
  exact fun h ↦ (by decide : ¬ (2 : Fin 4) < 1) h.2.2.2.1

theorem backwards : ¬ ∃ a : Arrow 2 plus minus, a.word = [3, 1, 2, 0] := by
  rw [Arrow.exists_word_iff]
  exact fun h ↦ (by decide : (3 : Fin 4) ≠ 0) h.1

end LeanFormalizations.WalkingSquiggleCategoryTests
