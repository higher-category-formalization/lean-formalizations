module

import RiehlVerity.InfinityCosmos.EnrichedSkeletonExtension
import RiehlVerity.InfinityCosmos.WalkingAdjunctionRestriction
import RiehlVerity.InfinityCosmos.WalkingDegeneracyImage
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialNerve

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace LeanFormalizations.EnrichedSkeletonTests
open WalkingAdjunction EnrichedSkeleton

/-- A nondegenerate two-simplex in the enriched one-skeleton. The two
factors are distinct degeneracies of the unit of the walking adjunction. -/
theorem composite :
    ∃ a : (high ⟶[SSet.{u}] high) _⦋2⦌, Generated 1 a ∧
      a ∈ (high ⟶[SSet] high).nonDegenerate 2 := by
  let e := generators.{u}.η.edge
  let X := high.{u} ⟶[SSet] high
  let a := (eComp SSet high high high).app (op ⦋2⦌) (X.σ 0 e, X.σ 1 e)
  have he : Generated 1 e := Generated.low e (by decide)
  refine ⟨a, Generated.comp (Generated.restrict (SimplexCategory.σ 0).op he)
    (Generated.restrict (SimplexCategory.σ 1).op he), ?_⟩
  have seen (i : Fin 2) : i.castSucc.succ ∈ (arrows high high 2 a).word := by
    unfold a X
    rw [word_comp, SimplicialObject.σ, SimplicialObject.σ, arrows_map, arrows_map,
      Arrow.word_sigma, Arrow.word_sigma]
    unfold e
    fin_cases i <;> decide
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
  rintro hx
  obtain ⟨i, b, hb⟩ := Set.mem_iUnion.mp hx
  have hs := seen i
  rw [← hb, SimplicialObject.σ, arrows_map] at hs
  exact (arrows high high 1 b).missing_sigma i hs

theorem thickening (J : Type u) [LinearOrder J] (C : Type v) [EnrichedCategory SSet.{u} C]
    (F : EnrichedFunctor SSet.{u} (EnrichedSkeleton 2 C) (SimplicialThickening J)) :
    ∃! G : EnrichedFunctor SSet.{u} C (SimplicialThickening J),
      (inclusion 2 C).comp SSet G = F :=
  nerve_extension.{v, u, u, u} (fun x y ↦ ⟨(x ⟶ y), inferInstance, ⟨Iso.refl _⟩⟩) F

theorem wrong_diagonal {A : Type u} [Category.{v} A] {x y z : A}
    (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) (hne : f ≫ g ≠ h) :
    ¬ ∃ t : (nerve A) _⦋2⦌, (nerve A).δ 2 t = ComposableArrows.mk₁ f ∧
      (nerve A).δ 0 t = ComposableArrows.mk₁ g ∧
      (nerve A).δ 1 t = ComposableArrows.mk₁ h :=
  fun ht ↦ hne ((triangle_exists_iff f g h).mp ht)

end LeanFormalizations.EnrichedSkeletonTests
