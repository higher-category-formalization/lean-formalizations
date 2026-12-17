module

import LeanFormalizations.Quasicategories.SubdivisionRightCone

open CategoryTheory Opposite PartialOrder SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev SubsetsOfThree := NonemptyFiniteChains (ULift.{0} (Fin 3))

private def one : SubsetsOfThree where
  finset := {ULift.up 0}
  comparable a b := le_total a.val b.val

private def two : SubsetsOfThree where
  finset := {ULift.up 0, ULift.up 2}
  comparable a b := le_total a.val b.val

private theorem one_le_two : one ≤ two :=
  Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)

private def flagInBase : (SimplexCategory.sd.{0}.obj ⦋2⦌) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE one_le_two)

private def flagToApex : (SimplexCategory.sd.{0}.obj ⦋2⦌) _⦋2⦌ :=
  ComposableArrows.mk₂ (homOfLE one_le_two)
    (homOfLE (show two ≤ subdivisionFullSet 2 from Finset.subset_univ _))

private theorem backToFlag {d : ℕ} (flag : (SimplexCategory.sd.{0}.obj ⦋2⦌) _⦋d⦌) :
    (stdSimplex.sdIso.app ⦋2⦌).hom.app (op ⦋d⦌)
      ((stdSimplex.sdIso.app ⦋2⦌).inv.app (op ⦋d⦌) flag) = flag := by
  simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id,
    NatTrans.id_app, ConcreteCategory.id_apply]

-- The proper flag {0} ⊂ {0,2} has a common omitted vertex, 1.
example :
    (stdSimplex.sdIso.app ⦋2⦌).inv.app (op ⦋1⦌) flagInBase ∈
      (Subcomplex.range (subdivisionRightConeBase 2)).obj (op ⦋1⦌) := by
  rw [mem_range_subdivisionRightConeBase_iff, backToFlag]
  refine ⟨1, ?_⟩
  intro j
  fin_cases j
  · change (ULift.up (1 : Fin 3)) ∉ one.finset
    decide
  · change (ULift.up (1 : Fin 3)) ∉ two.finset
    decide

-- Appending the full subset makes the flag leave the base.
example :
    (stdSimplex.sdIso.app ⦋2⦌).inv.app (op ⦋2⦌) flagToApex ∉
      (Subcomplex.range (subdivisionRightConeBase 2)).obj (op ⦋2⦌) := by
  rw [mem_range_subdivisionRightConeBase_iff, backToFlag]
  rintro ⟨i, h⟩
  exact h 2 (Finset.mem_univ (ULift.up i))

-- In dimension zero only the apex remains.
example : IsEmpty (SubdivisionProperSubsets.{0} 0) :=
  ⟨fun s ↦ s.property (NonemptyFiniteChains.ext (Finset.eq_univ_of_forall
    (fun i ↦ by
      obtain ⟨j, hj⟩ := s.val.nonempty
      have hj0 := j.down.isLt
      have hi0 := i.down.isLt
      have hji : j = i := ULift.ext (Fin.ext (by omega))
      exact hji ▸ hj)))⟩

example :
    simplicialJoinInr (nerve (SubdivisionProperSubsets.{0} 0)) Δ[0] ≫
      (subdivisionRightConeIso 0).hom =
      SSet.const (ComposableArrows.mk₀ (subdivisionFullSet 0)) ≫
        (stdSimplex.sdIso.app ⦋0⦌).inv :=
  subdivisionRightConeIso_inr 0

end

end LeanFormalizations.Quasicategories
