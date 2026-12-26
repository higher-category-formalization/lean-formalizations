module

import LeanFormalizations.InfinityCosmos.WalkingAtomicCuts

namespace LeanFormalizations.WalkingAtomicCutsTests

open CategoryTheory WalkingAdjunction Sign

theorem singleton (n : ℕ) (s : Sign) :
    (Arrow.identity n s).interior = [] ∧ ¬ (Arrow.identity n s).Atomic :=
  ⟨rfl, fun h ↦ h.1 ⟨rfl, rfl⟩⟩

private def wave : Arrow 2 minus plus :=
  ⟨[1, 2, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

theorem atomic_wave : wave.Atomic := by
  rw [Arrow.atomic_iff, Arrow.isIdentity_iff]
  refine ⟨by decide, ?_⟩
  rintro (_ | _) <;> decide

private def zigzag : Arrow 0 minus minus :=
  ⟨[1, 0, 1, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩

theorem both_signs (r : Sign) : ∃ (b : Arrow 0 minus r) (c : Arrow 0 r minus),
    b.comp c = zigzag ∧ ¬ b.IsIdentity ∧ ¬ c.IsIdentity := by
  apply (zigzag.factors_iff r).mpr
  cases r <;> decide

theorem repeated :
    (∃! p : Arrow 0 minus plus × Arrow 0 plus minus, p.1.comp p.2 = zigzag ∧
      ¬ p.1.IsIdentity ∧ ¬ p.2.IsIdentity ∧ p.2.width = 1) ∧
    (∃! p : Arrow 0 minus plus × Arrow 0 plus minus, p.1.comp p.2 = zigzag ∧
      ¬ p.1.IsIdentity ∧ ¬ p.2.IsIdentity ∧ p.2.width = 3) :=
  ⟨zigzag.split_at (r := plus) (xs := []) (ys := [0, 1]) rfl,
   zigzag.split_at (r := plus) (xs := [1, 0]) (ys := []) rfl⟩

theorem stage_composite {n : ℕ} {x y z : Stage n} (b : x ⟶ y) (c : y ⟶ z)
    (hb : ¬ Arrow.IsIdentity b) (hc : ¬ Arrow.IsIdentity c) :
    ¬ Arrow.Atomic (b ≫ c) :=
  fun h ↦ (h.2 b c rfl).elim hb hc

end LeanFormalizations.WalkingAtomicCutsTests
