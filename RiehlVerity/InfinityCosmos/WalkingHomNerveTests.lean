module

import RiehlVerity.InfinityCosmos.WalkingHomNerve
import RiehlVerity.InfinityCosmos.WalkingAdjunctionTriangles

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingHomNerveTests
open WalkingAdjunction

theorem marked_edges :
    (homNerveIso high high).hom.app _ generators.{u}.η.edge =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk generators.η) ∧
    (homNerveIso low low).hom.app _ generators.{u}.ε.edge =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk generators.ε) :=
  ⟨homNerveIso_edge _, homNerveIso_edge _⟩

theorem marked_arrows :
    (homNerveIso high low).hom.app _ generators.{u}.left =
      nerveEquiv.symm (SSet.HomotopyCategory.mk generators.left) ∧
    (homNerveIso low high).hom.app _ generators.{u}.right =
      nerveEquiv.symm (SSet.HomotopyCategory.mk generators.right) :=
  ⟨homNerveIso_vertex _, homNerveIso_vertex _⟩

/-- A two-by-two splice with actual cancellation on both sides. -/
theorem double_triangle :
    ∃! a : (high ⟶[SSet.{u}] low) _⦋4⦌,
      (high ⟶[SSet] low).map (subinterval 0 2 (by decide)).op a = generatorTriangles.left ∧
      (high ⟶[SSet] low).map (subinterval 2 2 (by decide)).op a = generatorTriangles.left ∧
      (arrows high low 4 a).word = [0, 2, 1, 4, 3, 5] := by
  let a : (high ⟶[SSet.{u}] low) _⦋4⦌ := (arrows high low 4).symm (show Arrow 4 .plus .minus from
    ⟨[2, 1, 4, 3, 5], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)
  have hl : (high ⟶[SSet] low).map (subinterval 0 2 (by decide)).op a =
      generatorTriangles.{u}.left := by
    apply (arrows high low 2).injective
    apply Arrow.word_injective
    rw [arrows_map, Arrow.word_subinterval]
    unfold a
    decide
  have hr : (high ⟶[SSet] low).map (subinterval 2 2 (by decide)).op a =
      generatorTriangles.{u}.left := by
    apply (arrows high low 2).injective
    apply Arrow.word_injective
    rw [arrows_map, Arrow.word_subinterval]
    unfold a
    decide
  exact ⟨a, ⟨hl, hr, rfl⟩, fun _ h ↦ hom_ext_subinterval (show 2 + 2 = 4 from rfl)
    (h.1.trans hl.symm) (h.2.1.trans hr.symm)⟩

theorem supplied_comparison (x y : Adj.{u}) (F : (x ⟶[SSet] y) ⟶
    nerve (x ⟶[SSet] y).HomotopyCategory)
    (h : (SSet.truncation 2).map F =
      SSet.Truncated.HomotopyCategory.homToNerveMk (𝟭 (x ⟶[SSet] y).HomotopyCategory)) :
    IsIso F :=
  Quasicategories.StrictSegalNerve.isIso_of_truncation (homStrictSegal x y) F h

end LeanFormalizations.WalkingHomNerveTests
