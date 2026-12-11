module

public import LeanFormalizations.CompleteSegalSpaces.Basic
public import LeanFormalizations.CompleteSegalSpaces.SegalCotensor

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant

/-!
# Transposed restriction tests for complete Segal spaces

The Rezk completeness restriction gives the coherent-source lifting
condition for vertical monomorphism restrictions after transposition.
Together with the transposed form of the Segal horn tests, this
characterizes the complete Segal condition of Riehl–Verity,
*Elements of ∞-Category Theory*, E.2.1(i)–(iii).
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- Rezk completeness is equivalent to coherent-source lifting after
transposing every vertical monomorphism restriction. -/
theorem isRezkComplete_iff_transpose_coherentSource (W : SimplicialObject SSet.{u}) :
    IsRezkComplete W ↔
      ∀ {A B : SSet.{u}} (j : A ⟶ B) [Mono j],
        HasLiftingProperty SSet.coherentIso.sourceInclusion
          (horizontalRestriction (transposeSimplicialSpace W) j) := by
  unfold IsRezkComplete
  rw [← SSet.rlp_monomorphisms]
  constructor
  · intro h A B j hj
    exact (horizontalRestriction_hasLiftingProperty_iff_transpose W
      SSet.coherentIso.sourceInclusion j).1 (h j hj)
  · intro h A B j hj
    let _ : Mono j := hj
    exact (horizontalRestriction_hasLiftingProperty_iff_transpose W
      SSet.coherentIso.sourceInclusion j).2 (h j)

set_option backward.isDefEq.respectTransparency false in
/-- A Reedy-fibrant simplicial space is complete Segal precisely when every
transposed restriction along a vertical monomorphism is a quasicategory
isofibration. -/
theorem isCompleteSegalSpaceSpec_iff_transpose_isofibrations (W : SimplicialObject SSet.{u}) :
    IsCompleteSegalSpaceSpec W ↔ IsReedyFibrant W ∧
      ∀ {A B : SSet.{u}} (j : A ⟶ B) [Mono j],
        SSet.quasicategoryIsofibrations (horizontalRestriction (transposeSimplicialSpace W) j) := by
  constructor
  · intro h
    refine ⟨h.1.1, ?_⟩
    intro A B j hj
    exact (SSet.quasicategoryIsofibrations_iff _).2
      ⟨innerFibration_transposeHorizontalRestriction_of_isSegalSpace h.1 j,
        (isRezkComplete_iff_transpose_coherentSource W).1 h.2 j⟩
  · rintro ⟨hReedy, h⟩
    refine ⟨⟨hReedy, ?_⟩, (isRezkComplete_iff_transpose_coherentSource W).2 ?_⟩
    · intro n i h0 hn A B j hj
      let _ : Mono j := SSet.modelCategoryQuillen.I_le_monomorphisms _ hj
      apply (horizontalRestriction_hasLiftingProperty_iff_transpose W (SSet.horn (n + 2) i).ι j).2
      have hp := ((SSet.quasicategoryIsofibrations_iff _).1 (h j)).1
      exact (SSet.innerFibration_iff _).1 hp _ ⟨i, h0, hn⟩
    · intro A B j hj
      exact ((SSet.quasicategoryIsofibrations_iff _).1 (h j)).2

-- Test the transposed boundary restriction on the coherent nerve of the
-- walking isomorphism, including its actual coherent-source lift condition.
example :
    let W := coherentNerve.obj SSet.coherentIso.{0}
    HasLiftingProperty SSet.coherentIso.sourceInclusion
      (horizontalRestriction (transposeSimplicialSpace W) (SSet.boundary 1).ι) := by
  intro W
  have hA : SSet.categoricalFibrations (terminal.from SSet.coherentIso.{0}) :=
    antitone_rlp inf_le_left _ SSet.coherentIso.rlp_terminal_from
  have hW : IsCompleteSegalSpaceSpec W :=
    ⟨coherentNerve_isSegalSpace_of_categoricalFibrant _ hA, by
      unfold IsRezkComplete
      rw [← SSet.rlp_monomorphisms]
      exact coherentNerve_coherentSourceRestriction_rlp_monomorphisms _ hA⟩
  have h := ((isCompleteSegalSpaceSpec_iff_transpose_isofibrations W).1 hW).2 (SSet.boundary 1).ι
  exact ((SSet.quasicategoryIsofibrations_iff _).1 h).2

end LeanFormalizations.CompleteSegalSpaces
