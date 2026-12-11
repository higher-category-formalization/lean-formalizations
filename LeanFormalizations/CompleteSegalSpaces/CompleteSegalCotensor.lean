module

public import LeanFormalizations.CompleteSegalSpaces.RezkRestrictionTranspose

import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Cotensors of complete Segal spaces

Vertical weighted limits of a Segal space are quasicategories. For a
complete Segal space, their restrictions along monomorphisms are
isofibrations, and the existing Leibniz cotensor theorem gives the
coherent-source lift for ordinary exponentiation. Transposition and
the weighted-limit comparison give the actual Rezk test after
cotensoring. This supplies closure under the ambient cotensors of
Riehl–Verity, *Elements of ∞-Category Theory*, E.1.3(i) and E.2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- Weighting a Segal space in its vertical direction gives a quasicategory. -/
theorem quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace
    {W : SimplicialObject SSet.{u}} (hW : IsSegalSpace W) (B : SSet.{u}) :
    SSet.Quasicategory (horizontalWeightedLimit (transposeSimplicialSpace W) B) := by
  let j : (∂Δ[0] : SSet.{u}) ⟶ B := initialBoundaryZero.to B
  let _ : Mono j := by
    let e := initialBoundaryZero.uniqueUpToIso (initialIsInitial (C := SSet.{u}))
    have eq : j = e.hom ≫ initial.to B := initialBoundaryZero.hom_ext _ _
    rw [eq]
    infer_instance
  let p := horizontalRestriction (transposeSimplicialSpace W) j
  exact (SSet.quasicategory_iff_of_isTerminal p
    (matchingObjectZeroTerminal (transposeSimplicialSpace W))).2
      (innerFibration_transposeHorizontalRestriction_of_isSegalSpace hW j)

set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient cotensor of a complete Segal space by any vertically
discrete simplicial weight is a complete Segal space. -/
theorem isCompleteSegalSpaceSpec_verticallyDiscreteCotensor
    {W : SimplicialObject SSet.{u}} (hW : IsCompleteSegalSpaceSpec W) (K : SSet.{u}) :
    IsCompleteSegalSpaceSpec ((ihom (verticallyDiscrete.obj K)).obj W) := by
  refine ⟨isSegalSpace_verticallyDiscreteCotensor hW.1 K, ?_⟩
  unfold IsRezkComplete
  rw [← SSet.rlp_monomorphisms]
  intro A B j hj
  let _ : Mono j := hj
  let p := horizontalRestriction (transposeSimplicialSpace W) j
  have hp : SSet.quasicategoryIsofibrations p :=
    ((isCompleteSegalSpaceSpec_iff_transpose_isofibrations W).1 hW).2 j
  let _ : SSet.Quasicategory (horizontalWeightedLimit (transposeSimplicialSpace W) A) :=
    quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hW.1 A
  have hExp : SSet.quasicategoryIsofibrations ((ihom K).map p) :=
    Quasicategories.quasicategoryIsofibrations_leibnizCotensor hp
      (Functor.PullbackObjObj.ofIsInitial internalHom (initial.to K) p initialIsInitial)
  let s := SSet.coherentIso.sourceInclusion.{u}
  have hProd : HasLiftingProperty (K ◁ s) p :=
    ((ihom.adjunction K).hasLiftingProperty_iff s p).2
      ((SSet.quasicategoryIsofibrations_iff _).1 hExp).2
  let Y := (ihom (verticallyDiscrete.obj K)).obj W
  let e : Arrow.mk (horizontalRestriction Y s) ≅ Arrow.mk (horizontalRestriction W (K ◁ s)) :=
    Arrow.isoMk (horizontalWeightedLimitCotensorIso K SSet.coherentIso W)
      (horizontalWeightedLimitCotensorIso K Δ[0] W)
      (horizontalWeightedLimitCotensorIso_restriction K s W).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_right j e).2
    ((horizontalRestriction_hasLiftingProperty_iff_transpose W (K ◁ s) j).2 hProd)

-- The cotensor of the discrete two-object complete Segal space by the
-- walking arrow satisfies the coherent-source test against a 1-boundary.
example :
    let W := constantDiscrete Bool
    let Y := (ihom (verticallyDiscrete.obj (Δ[1] : SSet.{0}))).obj W
    HasLiftingProperty (SSet.boundary 1).ι
      (horizontalRestriction Y SSet.coherentIso.sourceInclusion) := by
  intro W Y
  exact (isCompleteSegalSpaceSpec_verticallyDiscreteCotensor
    (isCompleteSegalSpaceSpec_constantDiscrete Bool) Δ[1]).2 _
      (SSet.modelCategoryQuillen.boundary_ι_mem_I 1)

end LeanFormalizations.CompleteSegalSpaces
