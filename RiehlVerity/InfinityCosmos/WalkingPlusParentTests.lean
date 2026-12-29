module

import RiehlVerity.InfinityCosmos.WalkingPlusParent
import RiehlVerity.InfinityCosmos.WalkingAdjunctionTriangles

/-!
# The first two parents are the marked counit and the triangle on f
-/

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunction.PlusParentTests

open Sign

private theorem counit_fillable :
    (arrows low low 1 generators.{u}.ε.edge).Fillable := by
  refine ⟨?_, (Arrow.atomic_iff _).mpr ⟨?_, ?_⟩, 1, [0], rfl, by decide⟩
  · intro i
    fin_cases i
    decide
  · erw [Arrow.isIdentity_iff]
    exact List.cons_ne_nil _ _
  · intro r
    cases r <;> decide

private theorem triangle_fillable :
    (arrows high low 2 generatorTriangles.{u}.left).Fillable := by
  refine ⟨?_, (Arrow.atomic_iff _).mpr ⟨?_, ?_⟩, 2, [1, 3], rfl, by decide⟩
  · intro i
    fin_cases i <;> decide
  · erw [Arrow.isIdentity_iff]
    exact List.cons_ne_nil _ _
  · intro r
    cases r <;> decide

theorem parent_right :
    ∃ h, (arrows low high 0 generators.{u}.right).plusParent h =
      arrows low low 1 generators.{u}.ε.edge := by
  have ha : (arrows low high 0 generators.{u}.right).Atomic := by
    rw [Arrow.atomic_iff, Arrow.isIdentity_iff]
    exact ⟨List.cons_ne_nil _ _, fun r ↦ by cases r <;> decide⟩
  refine ⟨ha, (Arrow.plusParent_unique ha counit_fillable.{u} (i := 1) ?_).2.symm⟩
  apply Arrow.word_injective
  erw [Arrow.word_act, cut_coface]
  decide

theorem parent_unit :
    ∃ h, (arrows high high 1 generators.{u}.η.edge).plusParent h =
      arrows high low 2 generatorTriangles.{u}.left := by
  have ha : (arrows high high 1 generators.{u}.η.edge).Atomic := by
    rw [Arrow.atomic_iff, Arrow.isIdentity_iff]
    exact ⟨List.cons_ne_nil _ _, fun r ↦ by cases r <;> decide⟩
  refine ⟨ha, (Arrow.plusParent_unique ha triangle_fillable.{u} (i := 2) ?_).2.symm⟩
  apply Arrow.word_injective
  erw [Arrow.word_act, cut_coface]
  decide

end LeanFormalizations.WalkingAdjunction.PlusParentTests
