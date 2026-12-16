module

public import LeanFormalizations.Quasicategories.RightFibrationTransportClass
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
# Initial evaluation detects invertibility of reverse edge transport

For any edge in the base of a right fibration, its canonical reverse class
is invertible exactly when initial evaluation of the actual section space
lifts against all simplicial monomorphisms. The terminal evaluation class is
already invertible and the initial evaluation is a Kan fibration.

This is the fixed-edge step in the proof of
[Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 4.6.10, p. 181](https://people.math.rochester.edu/faculty/doug/otherpapers/cisinski-HCHA.pdf#page=197).
It does not lift this statement to every vertex of a general simplex,
identify the full derived comparison in `RFib`, or prove Quillen's Theorem B.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.KanHomotopyCategory
open SSet

/-- Initial evaluation has invertible class exactly when it is a trivial Kan fibration. -/
theorem isIso_rightEdgeEvaluationClass_initial_iff_rlp
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    IsIso (rightEdgeEvaluationClass p hp g 1) ↔
      (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p g 1) := by
  let A := rightEdgeSectionObj p hp g
  let B := rightVertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ g)
  let r : A.obj ⟶ B.obj := edgeSectionEvaluation p g 1
  let : A.obj.KanComplex := A.isKan
  let : Fibration r := fibration_edgeSectionEvaluation_source_of_rightFibrations p hp g
  change IsIso (classOf (X := A) (Y := B) r) ↔ (monomorphisms SSet.{u}).rlp r
  constructor
  · intro h
    obtain ⟨s, ⟨H⟩, ⟨K⟩⟩ :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B) r).mp h
    exact rlp_monomorphisms_of_fibration_of_homotopyInverse r s H K
  · intro h
    obtain ⟨s, H, hs, h₀, h₁, -⟩ := exists_coherentSection_of_rlp_monomorphisms h
    refine ⟨⟨classOf (X := B) (Y := A) s, ?_, ?_⟩⟩
    · change classOf (X := A) (Y := A) (r ≫ s) = 𝟙 A
      exact (classOf_eq_iff_homotopy _ _).2 ⟨homotopyOfCoherentCylinder H h₀ h₁⟩
    · change classOf (X := B) (Y := B) (s ≫ r) = 𝟙 B
      exact congrArg (classOf (X := B) (Y := B)) hs

/-- The canonical reverse class tests triviality of the actual initial evaluation. -/
theorem isIso_reverseEdgeTransport_iff_rlp_initial
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    IsIso (reverseEdgeTransport p hp g) ↔
      (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p g 1) := by
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations p hp g)
  let A := rightEdgeSectionObj p hp g
  let B := rightVertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ g)
  let C := rightVertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ g)
  let t : B ⟶ A := classOf s
  have hcomp : t ≫ rightEdgeEvaluationClass p hp g 0 = 𝟙 B := by
    change classOf (X := B) (Y := B) (s ≫ edgeSectionEvaluation p g 0) = 𝟙 B
    exact congrArg (classOf (X := B) (Y := B)) hs
  have ht : IsIso t := by
    let := isIso_rightEdgeEvaluationClass_terminal p hp g
    have h : IsIso (t ≫ rightEdgeEvaluationClass p hp g 0) := by
      rw [hcomp]
      infer_instance
    exact (isIso_comp_right_iff t _).mp h
  have hrep : reverseEdgeTransport p hp g = t ≫ rightEdgeEvaluationClass p hp g 1 :=
    (reverseEdgeTransport_eq_of_terminalSection p hp g s hs).trans
      (classOf_comp (X := B) (Y := A) (Z := C) s (edgeSectionEvaluation p g 1))
  rw [hrep]
  exact (isIso_comp_left_iff _ _).trans (isIso_rightEdgeEvaluationClass_initial_iff_rlp p hp g)

/-- A Kan fibration has invertible canonical reverse transport along every edge. -/
theorem isIso_reverseEdgeTransport_of_kanFibration
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : rightFibrations p) [Fibration p] (g : Δ[1] ⟶ Y) :
    IsIso (reverseEdgeTransport p hp g) := by
  have hh := (HomotopicalAlgebra.fibration_iff p).mp (inferInstance : Fibration p)
  rw [kanFibrations_eq_left_inf_right] at hh
  exact (isIso_reverseEdgeTransport_iff_rlp_initial p hp g).mpr
    (rlp_monomorphisms_edgeSectionEvaluation_source p hh.1 g)

end LeanFormalizations.Quasicategories.KanHomotopyCategory
