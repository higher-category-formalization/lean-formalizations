module

public import LeanFormalizations.CompleteSegalSpaces.Reedy
public import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Segal spaces and the horizontal zero row

We use the inner-horn formulation of the Segal condition in Riehl–Verity,
*Elements of ∞-Category Theory* (2022), Definition E.2.1(ii). The trivial
fibration condition on horizontal horn restriction maps gives fillers in
the horizontal simplicial set of vertical vertices.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- A Reedy-fibrant simplicial space satisfies the horn Segal condition if restriction along
each horizontal inner horn has the right lifting property against vertical boundaries. -/
def IsSegalSpace (X : SimplicialObject SSet.{u}) : Prop :=
  IsReedyFibrant X ∧
    ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      SSet.modelCategoryQuillen.I.rlp (horizontalRestriction X Λ[n + 2, i].ι)

/-- The horizontal zero row of a Segal space is a quasicategory. -/
theorem IsSegalSpace.quasicategory_rowZero {X : SimplicialObject SSet.{u}}
    (hX : IsSegalSpace X) : SSet.Quasicategory (horizontalColumn X (op ⦋0⦌)) where
  hornFilling' n i horn h0 hn := by
    let p := horizontalRestriction X Λ[n + 2, i].ι
    let a : (∂Δ[0] : SSet.{u}) ⟶ horizontalWeightedLimit X Δ[n + 2] :=
      initialBoundaryZero.to _
    let b : (Δ[0] : SSet.{u}) ⟶ horizontalWeightedLimit X Λ[n + 2, i] :=
      SSet.yonedaEquiv.symm horn
    let : HasLiftingProperty (∂Δ[0] : SSet.Subcomplex (Δ[0] : SSet.{u})).ι p :=
      hX.2 n i h0 hn _ (SSet.modelCategoryQuillen.boundary_ι_mem_I 0)
    have sq : CommSq a ∂Δ[0].ι p b := ⟨initialBoundaryZero.hom_ext _ _⟩
    refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
    have h : SSet.yonedaEquiv (sq.lift ≫ p) = horn := by
      rw [sq.fac_right]
      exact Equiv.apply_symm_apply _ _
    exact h.symm

end LeanFormalizations.CompleteSegalSpaces
