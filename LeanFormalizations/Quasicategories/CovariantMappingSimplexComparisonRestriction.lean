module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexQuasiEquivalence

import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Restricting mapping simplex comparisons

Restricting a comparison over a standard simplex gives an actual comparison
into the pullback of its target. The marking and the cocartesian edges give
the marked-edge condition for the restricted comparison, as used in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L428-L459).
-/

open CategoryTheory Limits SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- A comparison over a standard simplex restricts into the actual target pullback. -/
noncomputable def covariantMappingSimplexComparisonRestriction {m n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    covariantMappingSimplex (g.toOrderHom.toFunctor ⋙ A) ⟶ pullback p (stdSimplex.map g) :=
  pullback.lift (covariantMappingSimplexMap A g ≫ q)
    (covariantMappingSimplexProjection (g.toOrderHom.toFunctor ⋙ A)) (by
      rw [Category.assoc, overBase]
      exact (isPullback_covariantMappingSimplexMap A g).w)

@[reassoc (attr := simp)]
theorem covariantMappingSimplexComparisonRestriction_fst {m n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    covariantMappingSimplexComparisonRestriction A p q overBase g ≫ pullback.fst p (stdSimplex.map g) =
      covariantMappingSimplexMap A g ≫ q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem covariantMappingSimplexComparisonRestriction_snd {m n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    covariantMappingSimplexComparisonRestriction A p q overBase g ≫ pullback.snd p (stdSimplex.map g) =
      covariantMappingSimplexProjection (g.toOrderHom.toFunctor ⋙ A) :=
  pullback.lift_snd _ _ _

/-- A restricted comparison carries marked edges to cocartesian edges of the pulled-back projection. -/
theorem covariantMappingSimplexComparisonRestriction_carriesMarked {m n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (carriesMarked : ∀ e ∈ covariantMappingSimplexMarkedEdges A, IsCocartesianEdge p (e ≫ q))
    (g : ⦋m⦌ ⟶ ⦋n⦌) {e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex (g.toOrderHom.toFunctor ⋙ A)}
    (he : e ∈ covariantMappingSimplexMarkedEdges (g.toOrderHom.toFunctor ⋙ A)) :
    IsCocartesianEdge (pullback.snd p (stdSimplex.map g))
      (e ≫ covariantMappingSimplexComparisonRestriction A p q overBase g) := by
  apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p (stdSimplex.map g))
  rw [Category.assoc, covariantMappingSimplexComparisonRestriction_fst, ← Category.assoc]
  exact carriesMarked _ ((covariantMappingSimplexMap_mem_markedEdges_iff A g e).2 he)

/-- The target of a restricted quasi-equivalence has the pulled-back cocartesian fibration. -/
theorem IsCovariantMappingSimplexQuasiEquivalence.restriction_cocartesian {m n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q)
    (g : ⦋m⦌ ⟶ ⦋n⦌) : cocartesianFibrations (pullback.snd p (stdSimplex.map g)) :=
  cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback p (stdSimplex.map g)) h.cocartesian

end LeanFormalizations.Quasicategories
