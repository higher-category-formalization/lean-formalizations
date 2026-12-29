module

import RiehlVerity.InfinityCosmos.WalkingAdjunctionTetrahedra

open CategoryTheory EnrichedCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunctionTetrahedraTests

open WalkingAdjunction Quasicategories.FixedFunctionMappingSpace
  Quasicategories.RightMappingComparison

theorem words :
    (arrows low low 3 generatorTetrahedra.ω).word = [0, 3, 1, 2, 0] ∧
    (arrows low low 3 generatorTetrahedra.τ).word = [0, 2, 1, 3, 0] ∧
    (arrows low low 2 generatorTetrahedra.μ).word = [0, 2, 1, 2, 0] :=
  ⟨rfl, rfl, rfl⟩

theorem omega_faces :
    (arrows low low 2 ((low ⟶[SSet] low).δ 3 generatorTetrahedra.ω)).word =
      [0, 3, 1, 2, 0] ∧
    (arrows low low 2 ((low ⟶[SSet] low).δ 2 generatorTetrahedra.ω)).word =
      [0, 2, 1, 2, 0] ∧
    (arrows low low 2 ((low ⟶[SSet] low).δ 1 generatorTetrahedra.ω)).word =
      [0, 2, 0] ∧
    (arrows low low 2 ((low ⟶[SSet] low).δ 0 generatorTetrahedra.ω)).word =
      [0, 2, 0, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [SimplicialObject.δ, word_map, cut_coface] <;> decide

theorem tau_faces :
    (arrows low low 2 ((low ⟶[SSet] low).δ 3 generatorTetrahedra.τ)).word =
      [0, 2, 1, 3, 0] ∧
    (arrows low low 2 ((low ⟶[SSet] low).δ 2 generatorTetrahedra.τ)).word =
      [0, 2, 1, 2, 0] ∧
    (arrows low low 2 ((low ⟶[SSet] low).δ 1 generatorTetrahedra.τ)).word =
      [0, 2, 0] ∧
    (arrows low low 2 ((low ⟶[SSet] low).δ 0 generatorTetrahedra.τ)).word =
      [0, 1, 0, 2, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [SimplicialObject.δ, word_map, cut_coface] <;> decide

theorem selected {D : SCat.{u}} (F : EnrichedFunctor SSet Adj.{u} D) :
    (tetrahedra F).ω = (F.map low low).app _ generatorTetrahedra.ω ∧
    (tetrahedra F).τ = (F.map low low).app _ generatorTetrahedra.τ ∧
    (tetrahedra F).μ = (F.map low low).app _ generatorTetrahedra.μ :=
  ⟨rfl, rfl, rfl⟩

theorem obstruction {D : SCat.{u}} {K : SSet.{u}} (φ : Adj.{u} → D)
    (b : Boundary (D := power K D) (φ high) (φ low)) (p : Triangles b)
    (h : IsEmpty (Tetrahedra p)) :
    ∀ f : K ⟶ space φ, throughTriangles f ≠ ⟨b, p⟩ := by
  intro f e
  exact (tetrahedra_of_mem_range (φ := φ) (K := K) (s := ⟨b, p⟩) ⟨f, e⟩).elim h.false

end LeanFormalizations.WalkingAdjunctionTetrahedraTests
