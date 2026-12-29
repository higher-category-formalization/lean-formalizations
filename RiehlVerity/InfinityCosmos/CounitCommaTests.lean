module

import RiehlVerity.InfinityCosmos.CounitComma
import RiehlVerity.InfinityCosmos.RowZeroRepresentativeLifts
import all RiehlVerity.InfinityCosmos.EligibleAdjunctionRepresentativesTests

/-!
# Counit projection and the two native model comparisons

Reuse the walking-arrow examples from `EligibleAdjunctionRepresentativesTests`.
A point of the comma fiber need not be an eligible counit.
-/

open CategoryTheory MonoidalCategory SimplicialCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.CounitCommaTests

open InfinityCosmos HomotopyTwoCategory CounitComma EligibleAdjunctionRepresentativesTests
open CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

attribute [local instance] qHom

private theorem identity_case :
    ∃ a : (eligibleCounitRepresentatives idI idI : SSet) _⦋0⦌,
      (pair interval interval).app _ ((includePair idI idI).app _ a.val) =
        (homEquiv' interval interval idI, homEquiv' interval interval idI) := by
  obtain ⟨a⟩ := identityVertices.2
  refine ⟨a, ?_⟩
  have h := ConcreteCategory.congr_hom (congr_app (includePair_pair idI idI) (op ⦋0⦌)) a.val
  exact h.trans (by
    change (sHom interval interval ⊗ sHom interval interval).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    simp
    rfl)

private theorem ineligible_case :
    (fixedLeft p).Nonempty ∧ eligibleCounitRepresentatives p (pick x) = ⊥ := by
  obtain ⟨⟨a⟩, h⟩ := excludedCounits
  obtain ⟨j, _, _⟩ := right_fiber p (pick x)
  exact ⟨⟨j.app _ a⟩, h⟩

private noncomputable abbrev R := rowZeroNativeEnrichedFunctor.{0}
private noncomputable abbrev N := coherentNerveCosmologicalFunctor.{0}.enriched

private theorem row_zero {U V : CompleteSegalSpace.{0}} (a : of U ⟶ of V) (b : of V ⟶ of U) :
    includePair a b ≫ CounitComma.map R U V =
      counitMappingFiberMap R a b ≫ includePair ((mapHom R U V).obj a) ((mapHom R V U).obj b) :=
  includePair_map a b R

private theorem coherent_nerve {U V : QCat.{0}} (a : of U ⟶ of V) (b : of V ⟶ of U) :
    includePair a b ≫ CounitComma.map N U V =
      counitMappingFiberMap N a b ≫ includePair ((mapHom N U V).obj a) ((mapHom N V U).obj b) :=
  includePair_map a b N

end LeanFormalizations.CounitCommaTests
