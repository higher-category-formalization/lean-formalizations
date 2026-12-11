module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexGluing
public import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# The initial-edge approximation to a covariant mapping simplex

Replace the initial product in the first-coface pushout by its restriction
to the union of the initial edge and the opposite face. The comparison to
the full mapping simplex is a cobase change of a product of the
inner-anodyne inclusion of that union. This gives the simplicial
approximation used in the covariant form of the composition argument in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L498-L518).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

private abbrev tailCoface (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ (0 : Fin (n + 2))

private noncomputable abbrev tailToInitialEdgeFace (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶ pushout (stdSimplex.{u}.δ (0 : Fin 2))
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) :=
  pushout.inr _ _

private noncomputable abbrev tailProductToMappingSimplex {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :=
  covariantMappingSimplexProductRestriction A (stdSimplex.map (tailCoface n)) ≫
    (isPullback_covariantMappingSimplexMap A (tailCoface n)).isoPullback.inv

/-- The mapping-simplex pushout with its initial product restricted to the
initial edge and the face opposite the initial vertex. -/
noncomputable abbrev covariantMappingSimplexInitialEdgeApproximation {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u}) : SSet.{u} :=
  pushout
    (A.obj 0 ◁ pushout.inr (stdSimplex.{u}.δ (0 : Fin 2))
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)))
    (covariantMappingSimplexProductRestriction A (stdSimplex.δ (0 : Fin (n + 2))) ≫
      (isPullback_covariantMappingSimplexMap A (SimplexCategory.δ (0 : Fin (n + 2)))).isoPullback.inv)

private theorem tailProduct_comparison {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :
    (A.obj 0 ◁ tailToInitialEdgeFace n) ≫ (A.obj 0 ◁ initialEdgeFaceComparison n) =
      A.obj 0 ◁ stdSimplex.map (tailCoface n) := by
  rw [← whiskerLeft_comp, initialEdgeFaceComparison_inr]
  rfl

/-- The actual comparison is induced by the initial product map and the unchanged tail. -/
noncomputable def covariantMappingSimplexInitialEdgeComparison {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u}) : covariantMappingSimplexInitialEdgeApproximation A ⟶
      covariantMappingSimplex A :=
  pushout.desc (f := A.obj 0 ◁ tailToInitialEdgeFace n) (g := tailProductToMappingSimplex A)
    ((A.obj 0 ◁ initialEdgeFaceComparison n) ≫ covariantMappingSimplexInitialProductMap A)
    (covariantMappingSimplexMap A (tailCoface n)) (by
      rw [← Category.assoc, tailProduct_comparison]
      exact (isPushout_covariantMappingSimplex_firstCoface A).w.symm)

@[reassoc (attr := simp)]
theorem covariantMappingSimplexInitialEdgeComparison_inl {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :
    pushout.inl _ _ ≫ covariantMappingSimplexInitialEdgeComparison A =
      (A.obj 0 ◁ initialEdgeFaceComparison n) ≫ covariantMappingSimplexInitialProductMap A :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem covariantMappingSimplexInitialEdgeComparison_inr {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :
    pushout.inr _ _ ≫ covariantMappingSimplexInitialEdgeComparison A =
      covariantMappingSimplexMap A (SimplexCategory.δ (0 : Fin (n + 2))) :=
  pushout.inr_desc _ _ _

/-- The initial-edge approximation is inner anodyne into the full mapping simplex. -/
theorem innerAnodyneExtensions_covariantMappingSimplexInitialEdgeComparison
    {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :
    SSet.innerAnodyneExtensions (covariantMappingSimplexInitialEdgeComparison A) := by
  have outer : IsPushout
      ((A.obj 0 ◁ tailToInitialEdgeFace n) ≫ (A.obj 0 ◁ initialEdgeFaceComparison n))
      (tailProductToMappingSimplex A) (covariantMappingSimplexInitialProductMap A)
      (pushout.inr _ _ ≫ covariantMappingSimplexInitialEdgeComparison A) := by
    rw [tailProduct_comparison, covariantMappingSimplexInitialEdgeComparison_inr]
    exact (isPushout_covariantMappingSimplex_firstCoface A).flip
  have square := outer.of_left (covariantMappingSimplexInitialEdgeComparison_inl A).symm
    (IsPushout.of_hasPushout (A.obj 0 ◁ tailToInitialEdgeFace n) (tailProductToMappingSimplex A))
  exact SSet.innerAnodyneExtensions.of_isPushout square.flip
    ((innerAnodyneExtensions_initialEdgeFaceComparison n).whiskerLeft (A.obj 0))

end LeanFormalizations.Quasicategories
