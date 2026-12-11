module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZeroEnrichedRecovery
public import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences

import LeanFormalizations.CompleteSegalSpaces.Finality
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Local equivalence of the coherent nerve

The realization–nerve mapping comparison identifies the local condition of
Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.3.8 and E.2.2(ii),
with a categorical equivalence condition on the actual counit. On coherent
nerve objects, the zero-row comparison detects exactly the same condition
on each simplicial hom.
-/

@[expose] public section

open CategoryTheory Category MonoidalClosed Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

local instance (priority := high + 1) counitCriterionQCatEnrichedCategory :
    EnrichedCategory SSet.{u} SSet.QCat.{u} := nativeNerveQCatEnrichedCategory

set_option backward.isDefEq.respectTransparency false in
/-- On a specific simplicial hom, the coherent-nerve map is a categorical
equivalence exactly when precomposition by the counit is. -/
theorem coherentNerveNative_hom_categoricalEquivalence_iff_preCounit (A B : SSet.QCat.{u}) :
    SSet.categoricalEquivalences (coherentNerveNativeEnrichedFunctor.map A B) ↔
      SSet.categoricalEquivalences ((pre (coherentNerveAdjunction.counit.app A.obj)).app B.obj) := by
  let f := coherentNerveSimplicialHomMap A.obj B.obj
  let e := (coherentNerveMappingSpaceIso (coherentNerve.obj A.obj)).hom.app B.obj
  have he : SSet.categoricalEquivalences e := SSet.categoricalEquivalences.of_isIso _
  have h := coherentNerveSimplicialHomMap_comp_mappingSpaceIso A.obj B.obj
  change SSet.categoricalEquivalences f ↔ _
  rw [← h]
  exact ⟨fun hf ↦ SSet.categoricalEquivalences.comp_mem f e hf he,
    fun hfe ↦ SSet.categoricalEquivalences.of_postcomp f e he hfe⟩

set_option backward.isDefEq.respectTransparency false in
/-- The counit at a quasicategory is a categorical equivalence exactly when
the native coherent nerve is a categorical equivalence on every hom out of it. -/
theorem coherentNerveCounit_categoricalEquivalence_iff_native_homs (A : SSet.QCat.{u}) :
    SSet.categoricalEquivalences (coherentNerveAdjunction.counit.app A.obj) ↔
      ∀ B : SSet.QCat.{u}, SSet.categoricalEquivalences (coherentNerveNativeEnrichedFunctor.map A B) := by
  rw [SSet.categoricalEquivalences_iff_pre]
  refine ⟨?_, ?_⟩
  · intro h B
    let : SSet.Quasicategory B.obj := B.property
    exact (coherentNerveNative_hom_categoricalEquivalence_iff_preCounit A B).2 (h B.obj)
  · intro h Q hQ
    exact (coherentNerveNative_hom_categoricalEquivalence_iff_preCounit A ⟨Q, hQ⟩).1 (h ⟨Q, hQ⟩)

set_option backward.isDefEq.respectTransparency false in
/-- On a pair of coherent nerve objects, the zero-row hom map is a
categorical equivalence exactly when the corresponding nerve hom map is. -/
theorem coherentNerveNative_hom_categoricalEquivalence_iff_zeroRow (A B : SSet.QCat.{u}) :
    SSet.categoricalEquivalences (coherentNerveNativeEnrichedFunctor.map A B) ↔
      SSet.categoricalEquivalences (rowZeroNativeEnrichedFunctor.map
        (coherentNerveNativeEnrichedFunctor.obj A) (coherentNerveNativeEnrichedFunctor.obj B)) := by
  let f := coherentNerveNativeEnrichedFunctor.map A B
  let g := rowZeroNativeEnrichedFunctor.map
    (coherentNerveNativeEnrichedFunctor.obj A) (coherentNerveNativeEnrichedFunctor.obj B)
  let : IsIso (f ≫ g) := isIso_coherentNerveRowZero_native_hom A B
  have hh : SSet.categoricalEquivalences (f ≫ g) := SSet.categoricalEquivalences.of_isIso _
  exact ⟨fun hf ↦ SSet.categoricalEquivalences.of_precomp f g hf hh,
    fun hg ↦ SSet.categoricalEquivalences.of_postcomp f g hg hh⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pointCoherentNerveCounit_categoricalEquivalence :
    SSet.categoricalEquivalences (coherentNerveAdjunction.counit.app (Δ[0] : SSet.{u})) := by
  let : PreservesLimits coherentNerve.{u} := coherentNerveAdjunction.rightAdjoint_preservesLimits
  let X := (Δ[0] : SSet.{u})
  let hX : IsTerminal X := SSet.stdSimplex.isTerminalObj₀
  let hN : IsTerminal (coherentNerve.obj X) := IsTerminal.isTerminalObj coherentNerve _ hX
  let e := coherentNerveRealization.mapIso (hN.uniqueUpToIso vertexObjectIsTerminal) ≪≫
    verticallyDiscreteRealizationIso.app X
  have hk : coherentNerveAdjunction.counit.app X = e.hom := hX.hom_ext _ _
  change SSet.categoricalEquivalences (coherentNerveAdjunction.counit.app X)
  rw [hk]
  exact SSet.categoricalEquivalences.of_isIso _

-- Check the actual nerve and zero-row maps from the point to a nonterminal
-- target with three vertices, via the actual realization counit at the point.
set_option backward.isDefEq.respectTransparency false in
example :
    let A : SSet.QCat.{0} := ⟨Δ[0], by
      let : IsIso (terminal.from (Δ[0] : SSet.{0})) :=
        isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
      exact (SSet.quasicategory_iff_innerFibration _).2
        ((SSet.innerFibration_iff _).2 (SSet.innerFibrations.of_isIso _))⟩
    let B : SSet.QCat.{0} := ⟨nerve (Fin 3), inferInstance⟩
    SSet.categoricalEquivalences (coherentNerveNativeEnrichedFunctor.map A B) ∧
      SSet.categoricalEquivalences (rowZeroNativeEnrichedFunctor.map
        (coherentNerveNativeEnrichedFunctor.obj A) (coherentNerveNativeEnrichedFunctor.obj B)) := by
  intro A B
  have hn := (coherentNerveCounit_categoricalEquivalence_iff_native_homs A).1
      pointCoherentNerveCounit_categoricalEquivalence B
  exact ⟨hn, (coherentNerveNative_hom_categoricalEquivalence_iff_zeroRow A B).1 hn⟩

end LeanFormalizations.CompleteSegalSpaces
