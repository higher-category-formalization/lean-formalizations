module

public import LeanFormalizations.Quasicategories.CartesianTriangleCancellation

import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Cocartesian triangle cancellation over a quasicategory

The opposite of the represented triangle reverses its two short edges.
The first cocartesian mark becomes the last Cartesian mark, so Cartesian
triangle cancellation compares the original last edge with its long edge.

[HTT Proposition 2.4.1.7 and dual convention](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L105-L138)
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

local notation "O" => SSet.opFunctor

private def oppositeTriangle {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    (Δ[2] : SSet.{u}) ⟶ X.op :=
  (stdSimplex.opIso ⦋2⦌).inv ≫ (O).map σ

private theorem oppositeTriangle_edge {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) (i : Fin 3) :
    stdSimplex.δ i ≫ oppositeTriangle σ = opEdgeMap (stdSimplex.δ i.rev ≫ σ) := by
  have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i)
  rw [SimplexCategory.rev_map_δ] at h
  change stdSimplex.δ i ≫ (stdSimplex.opIso ⦋2⦌).inv =
    (stdSimplex.opIso ⦋1⦌).inv ≫ (O).map (stdSimplex.δ i.rev) at h
  rw [oppositeTriangle, opEdgeMap, ← Category.assoc, h, Category.assoc, ← Functor.map_comp]

private theorem cocartesian_face_iff {X Y : SSet.{u}} (p : X ⟶ Y)
    (σ : (Δ[2] : SSet.{u}) ⟶ X) (i : Fin 3) :
    IsCocartesianEdge p (stdSimplex.δ i.rev ≫ σ) ↔
      IsCartesianEdge ((O).map p) (stdSimplex.δ i ≫ oppositeTriangle σ) := by
  rw [oppositeTriangle_edge]
  exact isCocartesianEdge_iff_isCartesianEdge_op p _

/-- Over a quasicategory, if the first edge of a triangle is cocartesian for
an inner fibration, then its last edge is cocartesian exactly when its
long edge is cocartesian. -/
theorem isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [SSet.InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hf : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ)) :
    IsCocartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) ↔
      IsCocartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  let : Y.op.Quasicategory := quasicategory_op
  let : SSet.InnerFibration ((O).map p) := (SSet.innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (SSet.mem_innerFibrations p))
  have first := cocartesian_face_iff p σ 0
  have last := cocartesian_face_iff p σ 2
  have long := cocartesian_face_iff p σ 1
  rw [show (0 : Fin 3).rev = 2 by decide] at first
  rw [show (2 : Fin 3).rev = 0 by decide] at last
  rw [show (1 : Fin 3).rev = 1 by decide] at long
  exact last.trans ((isCartesianEdge_first_iff_long_of_isCartesianEdge_last
    ((O).map p) (oppositeTriangle σ) (first.1 hf)).trans long.symm)

end LeanFormalizations.Quasicategories
