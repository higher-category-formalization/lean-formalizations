import LeanFormalizations.CompleteSegalSpaces.InitialVertexPullback
import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

-- In degree zero the second projection is inverse to the comparison, even for a
-- non-fibrant map. The other triangle uses the actual pullback condition.
example {E X : BisimplicialSet.{u}} (f : E ⟶ X) : IsIso (initialVertexPullbackMap f 0) := by
  let v := (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
  let a := X.map v
  let b := f.app (op ⦋0⦌)
  refine ⟨⟨pullback.snd a b, ?_, ?_⟩⟩
  · simp [a, b, v]
  · apply pullback.hom_ext
    · simpa [a, b, v] using (pullback.condition (f := a) (g := b)).symm
    · simp [a, b, v]

-- The second leg on the nondegenerate edge of Δ[1] sees its source (vertex 0),
-- not its target (vertex 1). Testing just the first leg cannot distinguish them.
example :
    let E := verticallyDiscrete.obj (Δ[1] : SSet.{0})
    let f := 𝟙 E
    let edge : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let z : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    let o : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
    let leg := initialVertexPullbackMap f 1 ≫ pullback.snd _ _
    leg.app (op ⦋0⦌) edge = z ∧ leg.app (op ⦋0⦌) edge ≠ o := by
  intro E f edge z o leg
  dsimp only [leg]
  rw [initialVertexPullbackMap_snd]
  refine ⟨rfl, fun h ↦ ?_⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg SSet.stdSimplex.obj₀Equiv h)

-- The family supported at vertex 1 (the category of elements of ∅ → ∗).
-- Over the walking edge, its unique vertex is compatible with the *last* endpoint,
-- not the initial endpoint. No edge of the total space maps to the walking edge.
example :
    let X := verticallyDiscrete.obj (Δ[1] : SSet.{0})
    let E := verticallyDiscrete.obj (Δ[0] : SSet.{0})
    let f : E ⟶ X := verticallyDiscrete.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    let d := op ⦋0⦌
    let e : (X.obj (op ⦋1⦌)).obj d := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let y : (E.obj d).obj d := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app d e ≠ (f.app d).app d y ∧
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app d e = (f.app d).app d y ∧
      ∀ z : (E.obj (op ⦋1⦌)).obj d, (f.app (op ⦋1⦌)).app d z ≠ e := by
  intro X E f d e y
  refine ⟨fun h ↦ ?_, rfl, fun z h ↦ ?_⟩
  · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg SSet.stdSimplex.obj₀Equiv h)
  · exact (by decide : (1 : Fin 2) ≠ 0)
      (congrArg (fun s : (Δ[1] : SSet.{0}) _⦋1⦌ ↦ s 0) h)

#print axioms initialVertexPullbackMap
#print axioms initialVertexPullbackMap_fst
#print axioms initialVertexPullbackMap_snd
#print axioms horizontalRestriction_stdSimplex_map
#print axioms initialVertexPullbackTargetIso
#print axioms initialVertexPullbackArrowIso
#print axioms rlp_horizontalInitialVertex_iff
#print axioms isReedyLeftFibration_iff_initialVertexPullback

end LeanFormalizations.CompleteSegalSpaces
