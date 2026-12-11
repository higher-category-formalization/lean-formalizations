module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexMarking
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexFibers
public import LeanFormalizations.Quasicategories.CocartesianFibrations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

import LeanFormalizations.Quasicategories.SectionSpacePostcomposition

/-!
# Quasi-equivalences from covariant mapping simplices

A comparison over a cocartesian fibration carries marked edges to cocartesian
edges and induces categorical equivalences on the strict vertex fibers. Over
the standard point the fiber condition is equivalent to categorical equivalence
of the comparison itself. These are the covariant forms of the definition and
the point case in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L404-L434).
-/

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- The comparison on the diagram value uses the actual strict pullback at the vertex. -/
noncomputable def covariantMappingSimplexFiberComparison {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (i : Fin (n + 1)) :
    A.obj i ⟶ pullback p (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) :=
  (covariantMappingSimplexVertexFiberIso A i).inv ≫
    vertexFiberMap (covariantMappingSimplexProjection A) p q overBase
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))

@[reassoc (attr := simp)]
theorem covariantMappingSimplexFiberComparison_fst {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (i : Fin (n + 1)) :
    covariantMappingSimplexFiberComparison A p q overBase i ≫
      pullback.fst p (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) =
    (covariantMappingSimplexVertexFiberIso A i).inv ≫ pullback.fst (covariantMappingSimplexProjection A)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ q := by
  simp [covariantMappingSimplexFiberComparison, vertexFiberMap, Category.assoc]

@[reassoc (attr := simp)]
theorem covariantMappingSimplexFiberComparison_snd {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (i : Fin (n + 1)) :
    covariantMappingSimplexFiberComparison A p q overBase i ≫
      pullback.snd p (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) =
    (covariantMappingSimplexVertexFiberIso A i).inv ≫ pullback.snd (covariantMappingSimplexProjection A)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) := by
  simp [covariantMappingSimplexFiberComparison, vertexFiberMap, Category.assoc]

/-- A quasi-equivalence from a covariant mapping simplex to a cocartesian fibration. -/
structure IsCovariantMappingSimplexQuasiEquivalence {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[n])
    (q : covariantMappingSimplex A ⟶ X) : Prop where
  cocartesian : cocartesianFibrations p
  overBase : q ≫ p = covariantMappingSimplexProjection A
  carriesMarked : ∀ e ∈ covariantMappingSimplexMarkedEdges A, IsCocartesianEdge p (e ≫ q)
  fiberwise : ∀ i, categoricalEquivalences (covariantMappingSimplexFiberComparison A p q overBase i)

set_option backward.isDefEq.respectTransparency false in
/-- Over the standard point the fiber comparison detects categorical equivalence of the actual map. -/
theorem categoricalEquivalences_covariantMappingSimplexFiberComparison_zero_iff
    (A : Fin 1 ⥤ SSet.{u}) {X : SSet.{u}} (p : X ⟶ Δ[0])
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A) :
    categoricalEquivalences (covariantMappingSimplexFiberComparison A p q overBase 0) ↔
      categoricalEquivalences q := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[0] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
  let : IsIso v := isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ v
  let : IsIso (pullback.fst p v) := (IsPullback.of_hasPullback p v).isIso_fst_of_isIso
  let : IsIso (pullback.fst (covariantMappingSimplexProjection A) v) :=
    (IsPullback.of_hasPullback (covariantMappingSimplexProjection A) v).isIso_fst_of_isIso
  let source := (covariantMappingSimplexVertexFiberIso A 0).inv ≫
    pullback.fst (covariantMappingSimplexProjection A) v
  let : IsIso source := by
    dsimp [source]
    infer_instance
  let e : Arrow.mk (covariantMappingSimplexFiberComparison A p q overBase 0) ≅ Arrow.mk q :=
    Arrow.isoMk (asIso source) (asIso (pullback.fst p v)) (by
      change source ≫ q = covariantMappingSimplexFiberComparison A p q overBase 0 ≫ pullback.fst p v
      rw [covariantMappingSimplexFiberComparison_fst]
      exact Category.assoc _ _ _)
  exact categoricalEquivalences.arrow_mk_iso_iff e

/-- A quasi-equivalence over the standard point is a categorical equivalence. -/
theorem IsCovariantMappingSimplexQuasiEquivalence.categoricalEquivalence_zero
    {A : Fin 1 ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[0]} {q : covariantMappingSimplex A ⟶ X}
    (h : IsCovariantMappingSimplexQuasiEquivalence A p q) : categoricalEquivalences q :=
  (categoricalEquivalences_covariantMappingSimplexFiberComparison_zero_iff A p q h.overBase).1 (h.fiberwise 0)

end LeanFormalizations.Quasicategories
