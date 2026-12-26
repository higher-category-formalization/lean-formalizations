module

import LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.PrescribedAdjunctionFillersTests
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The endpoints are the specified edges, including an unreachable target

The [nerve edges and composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L249)
are by Joël Riou (Mathlib, Apache-2.0).
We also use the [parallel pair](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Equalizers.lean)
by Kim Morrison and Markus Himmel and the [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory Limits SSet
open scoped Simplicial

universe v

namespace LeanFormalizations.PrescribedTrianglePathsTests

open Quasicategories PrescribedTriangle

noncomputable section

theorem specified {Q : SSet.{v}} [Q.Quasicategory] {x y z : Q _⦋0⦌}
    (e : Q.Edge x y) (d : Q.Edge y z) (b c : Q.Edge x z) (s : Edge.CompStruct e d b) :
    ∃ (W : SSet.{v}) (f : W ⟶ space e d c)
      (g : W ⟶ cylinderMappingFiber (edgePoint b) (edgePoint c)),
      W.KanComplex ∧ HasSimplicialHomotopyInverse f ∧ HasSimplicialHomotopyInverse g ∧
      ∀ u v : W _⦋0⦌, HasSimplicialHomotopyInverse (cylinderMappingFiberMap f u v) ∧
        HasSimplicialHomotopyInverse (cylinderMappingFiberMap g u v) := by
  rw [← center_diagonal e d b s]
  obtain ⟨h, k⟩ := path_comparison e d c (center e d b s)
  exact ⟨_, _, _, kan_toDiagonal e d c _, h, k, higher_comparison e d c _⟩

private abbrev l := nerve.edgeMk (C := WalkingParallelPair) WalkingParallelPairHom.left
private abbrev r := nerve.edgeMk (C := WalkingParallelPair) WalkingParallelPairHom.right
private abbrev i := nerve.edgeMk (𝟙 WalkingParallelPair.one)

private theorem leftTriangle : Nonempty (Edge.CompStruct l i l) :=
  (nerve.nonempty_compStruct_iff WalkingParallelPairHom.left (𝟙 WalkingParallelPair.one)
    WalkingParallelPairHom.left).mpr (Category.comp_id _)

theorem parallel :
    Nonempty ((cylinderMappingFiber (edgePoint l) (edgePoint l)) _⦋0⦌) ∧
    IsEmpty ((cylinderMappingFiber (edgePoint l) (edgePoint r)) _⦋0⦌) := by
  obtain ⟨s⟩ := leftTriangle
  obtain ⟨_, _, g, _, ⟨j, _⟩, _⟩ := specified l i l l s
  obtain ⟨_, f, _, _, _, ⟨k, _⟩, _⟩ := specified l i l r s
  refine ⟨⟨(j ≫ g).app _ (vertexEquiv l i l s)⟩, ⟨fun p ↦ ?_⟩⟩
  exact PrescribedAdjunctionFillersTests.emptyParallel.false ((k ≫ f).app _ p)

end

end LeanFormalizations.PrescribedTrianglePathsTests
