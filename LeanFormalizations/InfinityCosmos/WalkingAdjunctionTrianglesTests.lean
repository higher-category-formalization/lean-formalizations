module

import LeanFormalizations.InfinityCosmos.WalkingAdjunctionTriangles

open CategoryTheory EnrichedCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunctionTrianglesTests

open WalkingAdjunction Quasicategories.FixedFunctionMappingSpace
  Quasicategories.RightMappingComparison

theorem words :
    (arrows low high 2 generatorTriangles.right).word = [3, 1, 2, 0] ∧
    (arrows high low 2 generatorTriangles.left).word = [0, 2, 1, 3] :=
  ⟨rfl, rfl⟩

theorem right_faces :
    (arrows low high 1 ((low ⟶[SSet] high).δ 2 generatorTriangles.right)).word =
      [2, 1, 2, 0] ∧
    (arrows low high 1 ((low ⟶[SSet] high).δ 1 generatorTriangles.right)).word =
      [2, 0] ∧
    (arrows low high 1 ((low ⟶[SSet] high).δ 0 generatorTriangles.right)).word =
      [2, 0, 1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [SimplicialObject.δ, word_map, cut_coface] <;> decide

theorem left_faces :
    (arrows high low 1 ((high ⟶[SSet] low).δ 2 generatorTriangles.left)).word =
      [0, 2, 1, 2] ∧
    (arrows high low 1 ((high ⟶[SSet] low).δ 1 generatorTriangles.left)).word =
      [0, 2] ∧
    (arrows high low 1 ((high ⟶[SSet] low).δ 0 generatorTriangles.left)).word =
      [0, 1, 0, 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [SimplicialObject.δ, word_map, cut_coface] <;> decide

theorem selected {D : SCat.{u}} (F : EnrichedFunctor SSet Adj.{u} D) :
    (triangles F).left = (F.map high low).app _ generatorTriangles.left ∧
    (triangles F).right = (F.map low high).app _ generatorTriangles.right :=
  ⟨rfl, rfl⟩

theorem obstruction {D : SCat.{u}} {K : SSet.{u}} (φ : Adj.{u} → D)
    (b : Boundary (D := power K D) (φ high) (φ low)) (h : IsEmpty (Triangles b)) :
    ∀ f : K ⟶ space φ, familyBoundary f ≠ b := by
  intro f e
  exact (triangles_of_mem_range (φ := φ) (K := K) (b := b) ⟨f, e⟩).elim h.false

end LeanFormalizations.WalkingAdjunctionTrianglesTests
