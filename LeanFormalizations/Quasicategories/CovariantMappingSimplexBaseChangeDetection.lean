module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexQuasiEquivalenceRestriction
public import LeanFormalizations.Quasicategories.SimplicialPullbackComparisonSimplexCriterion

/-!
# Detecting categorical equivalences of mapping simplex base changes

The actual pullback comparison over a standard simplex agrees, up to the
canonical pullback isomorphisms, with the comparison from the reindexed
mapping simplex. Consequently, these restricted comparisons detect
categorical equivalence after every base change. In particular a
quasi-equivalence already gives categorical equivalences over all points.
This is the covariant form of the reduction in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L478-L487).
-/

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- The comparison from the reindexed mapping simplex identifies with the
strict pullback comparison over the given standard simplex. -/
@[expose] noncomputable def covariantMappingSimplexComparisonRestriction_arrowIso {m n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    Arrow.mk (covariantMappingSimplexComparisonRestriction A p q overBase g) ≅
      Arrow.mk ((simplicialPullbackComparisonNatTrans q overBase).app (Over.mk (stdSimplex.map g))) := by
  let b : (Δ[m] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map g
  let comparison : pullback b (covariantMappingSimplexProjection A) ⟶ pullback b p :=
    (simplicialPullbackComparisonNatTrans q overBase).app (Over.mk b)
  let square := (isPullback_covariantMappingSimplexMap A g).flip
  have first : comparison ≫ pullback.fst b p = pullback.fst b (covariantMappingSimplexProjection A) :=
    simplicialPullbackComparisonNatTrans_app_fst q overBase (Over.mk b)
  have second : comparison ≫ pullback.snd b p =
      pullback.snd b (covariantMappingSimplexProjection A) ≫ q :=
    simplicialPullbackComparisonNatTrans_app_snd q overBase (Over.mk b)
  refine Arrow.isoMk square.isoPullback (pullbackSymmetry p b) ?_
  change square.isoPullback.hom ≫ comparison =
    covariantMappingSimplexComparisonRestriction A p q overBase g ≫ (pullbackSymmetry p b).hom
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst]
    have restrictionSecond : covariantMappingSimplexComparisonRestriction A p q overBase g ≫
        pullback.snd p b = covariantMappingSimplexProjection (g.toOrderHom.toFunctor ⋙ A) :=
      covariantMappingSimplexComparisonRestriction_snd A p q overBase g
    rw [first, restrictionSecond]
    exact square.isoPullback_hom_fst
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd]
    have restrictionFirst : covariantMappingSimplexComparisonRestriction A p q overBase g ≫
        pullback.fst p b = covariantMappingSimplexMap A g ≫ q :=
      covariantMappingSimplexComparisonRestriction_fst A p q overBase g
    rw [second, restrictionFirst]
    exact square.isoPullback_hom_snd_assoc q

/-- Categorical equivalence after arbitrary base change of a mapping simplex
comparison can be tested on the comparisons from reindexed mapping simplices. -/
theorem categoricalEquivalences_covariantMappingSimplexComparison_iff_restrictions {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A) :
    (∀ T : Over (Δ[n] : SSet.{u}),
      categoricalEquivalences ((simplicialPullbackComparisonNatTrans q overBase).app T)) ↔
    (∀ (m : ℕ) (g : ⦋m⦌ ⟶ ⦋n⦌),
      categoricalEquivalences (covariantMappingSimplexComparisonRestriction A p q overBase g)) := by
  refine (categoricalEquivalences_simplicialPullbackComparison_iff_simplex_tests q overBase).trans ?_
  constructor
  · intro h m g
    exact (categoricalEquivalences.arrow_mk_iso_iff
      (covariantMappingSimplexComparisonRestriction_arrowIso A p q overBase g)).2
      (h m (stdSimplex.map g))
  · intro h m b
    obtain ⟨g, rfl⟩ := stdSimplex.map_surjective b
    exact (categoricalEquivalences.arrow_mk_iso_iff
      (covariantMappingSimplexComparisonRestriction_arrowIso A p q overBase g)).1 (h m g)

/-- A quasi-equivalence induces a categorical equivalence on the actual
pullback over any point of its base simplex. -/
theorem IsCovariantMappingSimplexQuasiEquivalence.categoricalEquivalence_pointPullback {n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]} {q : covariantMappingSimplex A ⟶ X}
    (h : IsCovariantMappingSimplexQuasiEquivalence A p q) (b : (Δ[0] : SSet.{u}) ⟶ Δ[n]) :
    categoricalEquivalences ((simplicialPullbackComparisonNatTrans q h.overBase).app (Over.mk b)) := by
  obtain ⟨g, rfl⟩ := stdSimplex.map_surjective b
  exact (categoricalEquivalences.arrow_mk_iso_iff
    (covariantMappingSimplexComparisonRestriction_arrowIso A p q h.overBase g)).1
    (h.restriction g).categoricalEquivalence_zero

end LeanFormalizations.Quasicategories
