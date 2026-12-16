import LeanFormalizations.CompleteSegalSpaces.NativeRowwiseKanEquivalences

open CategoryTheory CategoryTheory.MorphismProperty Opposite
open scoped Simplicial

namespace LeanFormalizations.CompleteSegalSpaces

-- Detect the distinct endpoints at bidegree (0, 0), then compare their
-- images under the native rowwise localization functor.
example :
    let X : BisimplicialSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{0})
    verticalIntervalEndpoint X 0 ≠ verticalIntervalEndpoint X 1 ∧
      rowKanEquivalences.Q.map (verticalIntervalEndpoint X 0) =
        rowKanEquivalences.Q.map (verticalIntervalEndpoint X 1) := by
  intro X
  refine ⟨?_, map_verticalIntervalEndpoints_eq _ rowKanEquivalences.Q_inverts X⟩
  intro h
  let z : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let o : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app h (op ⦋0⦌)) (op ⦋0⦌)) z
  change (z,z) = (z,o) at e
  have e' : z = o := congrArg Prod.snd e
  exact (by decide : (0 : Fin 2) ≠ 1) (by
    simpa only [z, o, Equiv.apply_symm_apply] using congrArg SSet.stdSimplex.obj₀Equiv e')

#print axioms rowKanEquivalences_iff
#print axioms rowKanEquivalences_of_anodyne
#print axioms verticalIntervalEndpoint_projection
#print axioms verticalIntervalEndpoint_one_rowKanEquivalence
#print axioms map_verticalIntervalEndpoints_eq

end LeanFormalizations.CompleteSegalSpaces
