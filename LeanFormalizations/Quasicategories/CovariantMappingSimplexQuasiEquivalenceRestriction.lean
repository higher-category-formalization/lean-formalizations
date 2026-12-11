module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexComparisonRestriction

/-!
# Strict fibers of restricted mapping simplex comparisons

The strict vertex comparison after restriction along a simplex operator agrees
with the old comparison at the image vertex via the canonical pullback
isomorphism. In particular, restriction preserves quasi-equivalences, as used in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L478-L487).
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

private theorem isPullback_restrictionVertex {m n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (g : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    IsPullback
      (pullback.fst (pullback.snd p (stdSimplex.map g))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)) ≫ pullback.fst p (stdSimplex.map g))
      (pullback.snd (pullback.snd p (stdSimplex.map g))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)))
      p (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (g.toOrderHom i))) := by
  simpa only [← Functor.map_comp, SimplexCategory.const_comp] using
    (IsPullback.of_hasPullback (pullback.snd p (stdSimplex.map g))
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i))).paste_horiz
      (IsPullback.of_hasPullback p (stdSimplex.map g))

/-- Taking a strict fiber after simplex restriction computes the original fiber at the image vertex. -/
noncomputable def covariantMappingSimplexRestrictionVertexFiberIso {m n : ℕ}
    {X : SSet.{u}} (p : X ⟶ Δ[n]) (g : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    pullback (pullback.snd p (stdSimplex.map g))
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)) ≅
    pullback p (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (g.toOrderHom i))) :=
  (isPullback_restrictionVertex p g i).isoPullback

@[reassoc (attr := simp)]
theorem covariantMappingSimplexRestrictionVertexFiberIso_hom_fst {m n : ℕ}
    {X : SSet.{u}} (p : X ⟶ Δ[n]) (g : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (covariantMappingSimplexRestrictionVertexFiberIso p g i).hom ≫
      pullback.fst p (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (g.toOrderHom i))) =
    pullback.fst (pullback.snd p (stdSimplex.map g))
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)) ≫ pullback.fst p (stdSimplex.map g) :=
  (isPullback_restrictionVertex p g i).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem covariantMappingSimplexRestrictionVertexFiberIso_hom_snd {m n : ℕ}
    {X : SSet.{u}} (p : X ⟶ Δ[n]) (g : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (covariantMappingSimplexRestrictionVertexFiberIso p g i).hom ≫
      pullback.snd p (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (g.toOrderHom i))) =
    pullback.snd (pullback.snd p (stdSimplex.map g))
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)) :=
  (isPullback_restrictionVertex p g i).isoPullback_hom_snd

private theorem covariantMappingSimplexVertexInclusion_map {m n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (g : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (covariantMappingSimplexVertexFiberIso (g.toOrderHom.toFunctor ⋙ A) i).inv ≫
      pullback.fst (covariantMappingSimplexProjection (g.toOrderHom.toFunctor ⋙ A))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)) ≫ covariantMappingSimplexMap A g =
    (covariantMappingSimplexVertexFiberIso A (g.toOrderHom i)).inv ≫
      pullback.fst (covariantMappingSimplexProjection A)
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (g.toOrderHom i))) := by
  rw [← Category.assoc, covariantMappingSimplexVertexFiberIso_inv_fst,
    covariantMappingSimplexVertexFiberIso_inv_fst]
  ext d : 2
  simp only [NatTrans.comp_app]
  rfl

/-- Under the canonical isomorphism of actual strict fibers, restriction gives the original comparison. -/
theorem covariantMappingSimplexFiberComparison_restriction {m n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (g : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    covariantMappingSimplexFiberComparison (g.toOrderHom.toFunctor ⋙ A)
      (pullback.snd p (stdSimplex.map g)) (covariantMappingSimplexComparisonRestriction A p q overBase g)
      (covariantMappingSimplexComparisonRestriction_snd A p q overBase g) i ≫
      (covariantMappingSimplexRestrictionVertexFiberIso p g i).hom =
    covariantMappingSimplexFiberComparison A p q overBase (g.toOrderHom i) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, covariantMappingSimplexRestrictionVertexFiberIso_hom_fst,
      covariantMappingSimplexFiberComparison_fst_assoc, covariantMappingSimplexComparisonRestriction_fst,
      covariantMappingSimplexFiberComparison_fst]
    simpa only [Category.assoc] using
      congrArg (fun f ↦ f ≫ q) (covariantMappingSimplexVertexInclusion_map A g i)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A covariant mapping simplex quasi-equivalence remains one after any simplex restriction. -/
theorem IsCovariantMappingSimplexQuasiEquivalence.restriction {m n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]} {q : covariantMappingSimplex A ⟶ X}
    (h : IsCovariantMappingSimplexQuasiEquivalence A p q) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    IsCovariantMappingSimplexQuasiEquivalence (g.toOrderHom.toFunctor ⋙ A)
      (pullback.snd p (stdSimplex.map g)) (covariantMappingSimplexComparisonRestriction A p q h.overBase g) := by
  refine ⟨h.restriction_cocartesian g, covariantMappingSimplexComparisonRestriction_snd A p q h.overBase g,
    fun _ he ↦ covariantMappingSimplexComparisonRestriction_carriesMarked A p q h.overBase h.carriesMarked g he,
    ?_⟩
  intro i
  let e : Arrow.mk (covariantMappingSimplexFiberComparison (g.toOrderHom.toFunctor ⋙ A)
      (pullback.snd p (stdSimplex.map g))
      (covariantMappingSimplexComparisonRestriction A p q h.overBase g)
      (covariantMappingSimplexComparisonRestriction_snd A p q h.overBase g) i) ≅
      Arrow.mk (covariantMappingSimplexFiberComparison A p q h.overBase (g.toOrderHom i)) :=
    Arrow.isoMk (Iso.refl _) (covariantMappingSimplexRestrictionVertexFiberIso p g i) (by
      rw [Iso.refl_hom, Category.id_comp]
      exact (covariantMappingSimplexFiberComparison_restriction A p q h.overBase g i).symm)
  exact (categoricalEquivalences.arrow_mk_iso_iff e).2 (h.fiberwise (g.toOrderHom i))

end LeanFormalizations.Quasicategories
