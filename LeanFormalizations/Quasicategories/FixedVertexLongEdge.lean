module

public import LeanFormalizations.Quasicategories.CylinderMappingCore
public import LeanFormalizations.Quasicategories.FixedVertexCorePullbacks

import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms

/-!
# The long edge of a fixed-vertex simplex

Cisinski (3.7.7.4). Restriction along the standard simplex edge from the
first to the last vertex gives a map to the fixed-endpoint cylinder
mapping space. On a parametrized family it restricts the actual cylinder.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

noncomputable section

namespace LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore

/-- The standard edge selecting the first and last vertices of the simplex. -/
abbrev simplexLongEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2] :=
  SSet.stdSimplex.map (SimplexCategory.diag (n + 2))

/-- The initial vertex of the long edge is the first original vertex. -/
theorem simplexLongEdge_zero (n : ℕ) :
    (simplexLongEdge.{u} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      liftedSimplexVertices.{u} (n + 1) (ULift.up 0) := by
  rw [liftedSimplexVertices_apply]
  ext i
  fin_cases i
  rfl

/-- The terminal vertex of the long edge is the last original vertex. -/
theorem simplexLongEdge_one (n : ℕ) :
    (simplexLongEdge.{u} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      liftedSimplexVertices.{u} (n + 1) (ULift.up (Fin.last (n + 2))) := by
  rw [liftedSimplexVertices_apply]
  ext i
  fin_cases i
  rfl

private abbrev simplexAmbientProjection (n : ℕ) {X : SSet.{u}}
    (a : Fin (n + 3) → X _⦋0⦌) :
    fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down) ⟶
      (ihom (Δ[n + 2] : SSet.{u})).obj X :=
  pullback.fst _ _ ≫ (equivalenceCore ((ihom (Δ[n + 2] : SSet.{u})).obj X)).ι

private theorem simplexAmbientProjection_evaluation (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) (i : Fin (n + 3)) :
    simplexAmbientProjection n a ≫
      PointwiseIsomorphisms.evaluation (Δ[n + 2] : SSet.{u}) X
        (liftedSimplexVertices.{u} (n + 1) (ULift.up i)) = SSet.const (a i) := by
  have h := isPullback_fixedCore_ambient (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down)
  have hi := congrArg (fun f ↦ f ≫ Pi.π (fun _ : ULift.{u} (Fin (n + 3)) ↦ X) (ULift.up i)) h.w
  simp only [Category.assoc, orderedEval_π, orderedPoint_π, SSet.comp_const,
    liftedSimplexVertices_apply, Function.comp_apply] at hi
  rw [liftedSimplexVertices_apply]
  exact hi

private theorem longEdgeEndpoints (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) :
    (simplexAmbientProjection n a ≫ (pre (simplexLongEdge n)).app X) ≫ arrowEndpoints X =
      pullback.snd (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
        (orderedCorePoint (a ∘ ULift.down)) ≫
        SSet.const (Y := X ⊗ X) (a 0, a (Fin.last (n + 2))) := by
  rw [SSet.comp_const (Z := X ⊗ X) _
    (show (X ⊗ X) _⦋0⦌ from (a 0, a (Fin.last (n + 2))))]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst]
    change simplexAmbientProjection n a ≫ (pre (simplexLongEdge n)).app X ≫
      PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u}) X
        (stdSimplex.obj₀Equiv.symm 0) = SSet.const (a 0)
    rw [PointwiseIsomorphisms.evaluation_precomposition, simplexLongEdge_zero]
    exact simplexAmbientProjection_evaluation n a 0
  · simp only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd]
    change simplexAmbientProjection n a ≫ (pre (simplexLongEdge n)).app X ≫
      PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u}) X
        (stdSimplex.obj₀Equiv.symm 1) = SSet.const (a (Fin.last (n + 2)))
    rw [PointwiseIsomorphisms.evaluation_precomposition, simplexLongEdge_one]
    exact simplexAmbientProjection_evaluation n a (Fin.last (n + 2))

/-- Cisinski (3.7.7.4). Restrict the fixed-vertex simplex fiber to its actual long edge. -/
def fixedVertexLongEdge (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) :
    fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down) ⟶
      cylinderMappingFiber (a 0) (a (Fin.last (n + 2))) :=
  (isPullback_cylinderEndpoints (a 0) (a (Fin.last (n + 2)))).lift
    (simplexAmbientProjection n a ≫ (pre (simplexLongEdge n)).app X) (pullback.snd _ _)
    (longEdgeEndpoints n a)

/-- In the arrow internal Hom, the map is precomposition with the actual long edge. -/
theorem fixedVertexLongEdge_inclusion (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) :
    fixedVertexLongEdge n a ≫ cylinderMappingFiberInclusion (a 0) (a (Fin.last (n + 2))) =
      pullback.fst (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
        (orderedCorePoint (a ∘ ULift.down)) ≫
      (equivalenceCore ((ihom (Δ[n + 2] : SSet.{u})).obj X)).ι ≫
      (pre (simplexLongEdge n)).app X := by
  rw [← Category.assoc]
  exact (isPullback_cylinderEndpoints (a 0) (a (Fin.last (n + 2)))).lift_fst _ _ _

/-- The long-edge map preserves the specified point underlying the two endpoint vertices. -/
theorem fixedVertexLongEdge_point (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) :
    fixedVertexLongEdge n a ≫ cylinderEndpointProjection (a 0) (a (Fin.last (n + 2))) =
      pullback.snd (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
        (orderedCorePoint (a ∘ ULift.down)) :=
  (isPullback_cylinderEndpoints (a 0) (a (Fin.last (n + 2)))).lift_snd _ _ _

/-- On an arbitrary simplicial parameter the map restricts the original family along the long edge. -/
theorem fixedVertexLongEdge_cylinder (n : ℕ) {X T : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌)
    (f : T ⟶ fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down)) :
    (cylinderMappingFiberHomEquiv (a 0) (a (Fin.last (n + 2)))
      (f ≫ fixedVertexLongEdge n a)).val =
      simplexLongEdge n ▷ T ≫ uncurry
        (f ≫ pullback.fst (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
          (orderedCorePoint (a ∘ ULift.down)) ≫
          (equivalenceCore ((ihom (Δ[n + 2] : SSet.{u})).obj X)).ι) := by
  rw [cylinderMappingFiberHomEquiv_uncurry]
  change uncurry ((f ≫ fixedVertexLongEdge n a) ≫
    cylinderMappingFiberInclusion (a 0) (a (Fin.last (n + 2)))) = _
  rw [Category.assoc f, fixedVertexLongEdge_inclusion,
    ← Category.assoc (pullback.fst _ _) _, ← Category.assoc f, uncurry_pre_app]

end LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore
