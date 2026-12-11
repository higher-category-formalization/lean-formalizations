module

public import LeanFormalizations.Quasicategories.CartesianFibrations
public import LeanFormalizations.Quasicategories.FibrationDuality
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Cartesian and cocartesian fibrations under opposite

Opposite exchanges the represented source and target of each simplicial
edge. The two strict lift equations and the normalized edge condition
then identify the cocartesian fibration predicate with the cartesian
fibration predicate on the opposite simplicial map.

[HTT Definition 2.4.2.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L301-L310)
-/

open CategoryTheory
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

open SSet

local notation "O" => SSet.opFunctor

/-- The represented opposite of a vertex. -/
@[expose]
def opVertexMap {X : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶ X.op :=
  (stdSimplex.opIso ⦋0⦌).inv ≫ (O).map x

/-- A represented edge in the opposite has the reversed endpoints. -/
theorem opEdgeMap_endpoint {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (i : Fin 2) :
    stdSimplex.δ i ≫ opEdgeMap e = opVertexMap (stdSimplex.δ i.rev ≫ e) := by
  have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i)
  rw [SimplexCategory.rev_map_δ] at h
  change stdSimplex.δ i ≫ (stdSimplex.opIso ⦋1⦌).inv =
    (stdSimplex.opIso ⦋0⦌).inv ≫ (O).map (stdSimplex.δ i.rev) at h
  rw [opEdgeMap, opVertexMap, ← Category.assoc, h, Category.assoc, ← Functor.map_comp]

/-- Reversing a represented edge commutes with postcomposition. -/
theorem opEdgeMap_comp {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ Y) :
    opEdgeMap (e ≫ p) = opEdgeMap e ≫ (O).map p := by
  dsimp only [opEdgeMap]
  rw [Functor.map_comp, Category.assoc]

private theorem opVertexMap_comp {X Y : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ X)
    (p : X ⟶ Y) : opVertexMap (x ≫ p) = opVertexMap x ≫ (O).map p := by
  dsimp only [opVertexMap]
  rw [Functor.map_comp, Category.assoc]

private theorem opStdSimplexMap_bijective (n : SimplexCategory) (X : SSet.{u}) :
    Function.Bijective (fun e : SSet.stdSimplex.obj n ⟶ X ↦
      (stdSimplex.opIso n).inv ≫ (O).map e) := by
  let ff : (O).FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  constructor
  · intro a b h
    exact ff.map_injective ((cancel_epi (stdSimplex.opIso n).inv).1 h)
  · intro f
    let i := stdSimplex.opIso.{u} n
    refine ⟨ff.preimage (i.hom ≫ f), ?_⟩
    dsimp only
    rw [ff.map_preimage, i.inv_hom_id_assoc]

/-- A simplicial map is cocartesian exactly when its opposite is cartesian. -/
theorem cocartesianFibrations_iff_op_cartesianFibrations {X Y : SSet.{u}} (p : X ⟶ Y) :
    cocartesianFibrations p ↔ cartesianFibrations ((O).map p) := by
  have hVertex : Function.Bijective (@opVertexMap X) := opStdSimplexMap_bijective ⦋0⦌ X
  have hVertexY : Function.Bijective (@opVertexMap Y) := opStdSimplexMap_bijective ⦋0⦌ Y
  have hEdge : Function.Bijective (@opEdgeMap X) := opStdSimplexMap_bijective ⦋1⦌ X
  have hEdgeY : Function.Bijective (@opEdgeMap Y) := opStdSimplexMap_bijective ⦋1⦌ Y
  have terminal {Z : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ Z) :
      stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap e =
        opVertexMap (stdSimplex.δ (1 : Fin 2) ≫ e) := opEdgeMap_endpoint e 0
  constructor
  · rintro ⟨hInner, hLift⟩
    refine ⟨(innerFibrations_iff_op_innerFibrations p).1 hInner, ?_⟩
    intro x' g' hg'
    obtain ⟨x, rfl⟩ := hVertex.2 x'
    obtain ⟨g, rfl⟩ := hEdgeY.2 g'
    change opVertexMap x ≫ (O).map p = stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap g at hg'
    rw [← opVertexMap_comp, terminal] at hg'
    obtain ⟨e, hx, hh, he⟩ := hLift x g (hVertexY.1 hg')
    exact ⟨opEdgeMap e, by rw [terminal, hx], by rw [← opEdgeMap_comp, hh],
      (isCocartesianEdge_iff_isCartesianEdge_op p e).1 he⟩
  · rintro ⟨hInner, hLift⟩
    refine ⟨(innerFibrations_iff_op_innerFibrations p).2 hInner, ?_⟩
    intro x g hg
    have h := hLift (opVertexMap x) (opEdgeMap g) (by
      rw [← opVertexMap_comp, terminal, hg])
    obtain ⟨e', hx, hh, he⟩ := h
    obtain ⟨e, rfl⟩ := hEdge.2 e'
    change stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap e = opVertexMap x at hx
    change opEdgeMap e ≫ (O).map p = opEdgeMap g at hh
    rw [terminal] at hx
    rw [← opEdgeMap_comp] at hh
    exact ⟨e, hVertex.1 hx, hEdgeY.1 hh,
      (isCocartesianEdge_iff_isCartesianEdge_op p e).2 he⟩

end LeanFormalizations.Quasicategories
