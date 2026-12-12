module

public import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationMonomorphisms
public import LeanFormalizations.CompleteSegalSpaces.HorizontalRestrictionTranspose
public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
public import LeanFormalizations.Quasicategories.EquivalenceCore

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMatching
import LeanFormalizations.CompleteSegalSpaces.CoherentNervePoset
import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationProjection
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreIsoClasses
import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# Restriction lifting and the coherent nerve

Restriction along a monomorphism induces an isofibration on function
quasicategories. We detect whether the monomorphism is a categorical
equivalence by testing the induced maps on cores against all simplex
boundaries, including the empty boundary.
See Riehl–Verity, *Elements of ∞-Category Theory*, 1.1.25–27, D.5.2(ii)
and 12.1.8–9.

For the counit of (E.2.3), the mapping-space comparison transports
these tests to the zero row of restriction into coherent nerves. This
gives a lifting criterion for the corresponding part of the local
condition in Definition 1.3.8(ii) and the proofs of E.1.2 and E.2.2.

Lifting on the entire function space also gives the matching test of
C.5.5 for the vertical transpose of a coherent nerve, using categorical
fibrations in the horizontal direction.
-/

@[expose] public section

open CategoryTheory MonoidalClosed MorphismProperty
open scoped Simplicial

universe u

namespace SSet

open LeanFormalizations.Quasicategories

/-- A simplicial mono is a categorical equivalence exactly when the
core of each restriction into a quasicategory lifts every boundary. -/
theorem categoricalEquivalences_iff_equivalenceCore_boundary_lifting
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    categoricalEquivalences i ↔
      ∀ (Q : SSet.{u}) [Quasicategory Q] (n : ℕ),
        HasLiftingProperty (boundary n).ι (equivalenceCoreMap ((pre i).app Q)) := by
  constructor
  · intro hi Q hQ n
    have h := rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
      (quasicategoryIsofibrations_pre_of_mono i Q) ((categoricalEquivalences_iff_pre i).1 hi Q)
    exact h _ inferInstance
  · intro h Q hQ
    apply bijective_hoIsoClasses_of_rlp_equivalenceCoreMap (f := (pre i).app Q)
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact h Q n

-- Restriction from a triangle to its composable pair is tested both
-- at the empty boundary and at the boundary of a triangle.
example :
    let i := (horn.{0} 2 1).ι
    let Q := nerve (Fin 3)
    let p := equivalenceCoreMap ((pre i).app Q)
    HasLiftingProperty (boundary 0).ι p ∧ HasLiftingProperty (boundary 2).ι p := by
  intro i Q p
  have h := (categoricalEquivalences_iff_equivalenceCore_boundary_lifting i).1
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence Q
  exact ⟨h 0, h 2⟩

end SSet

namespace LeanFormalizations.CompleteSegalSpaces

/-- The source naturality square identifies the two restrictions on
equivalence cores, for every bisimplicial map and simplicial target. -/
noncomputable def coherentNerveRestrictionCoreArrowIso
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (Q : SSet.{u}) :
    Arrow.mk (SSet.equivalenceCoreMap (rowZero.map ((pre f).app (coherentNerve.obj Q)))) ≅
      Arrow.mk (SSet.equivalenceCoreMap ((pre (coherentNerveRealization.map f)).app Q)) :=
  let e : Arrow.mk (rowZero.map ((pre f).app (coherentNerve.obj Q))) ≅
      Arrow.mk ((pre (coherentNerveRealization.map f)).app Q) :=
    Arrow.isoMk ((coherentNerveMappingSpaceIso Y).app Q) ((coherentNerveMappingSpaceIso X).app Q)
      (NatTrans.congr_app (coherentNerveMappingSpaceIso_natural_source f) Q).symm
  SSet.equivalenceCoreFunctor.mapArrow.mapIso e

/-- The realized vertically discrete counit passes the categorical
equivalence test iff restriction into each coherent nerve lifts every
boundary on the cores of the zero-row mapping spaces. -/
theorem realizedVerticallyDiscreteCounit_categoricalEquivalence_iff_coreBoundaryLifting
    (X : BisimplicialSet.{u}) :
    SSet.categoricalEquivalences
        (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X)) ↔
      ∀ (Q : SSet.{u}) [Q.Quasicategory] (n : ℕ),
        HasLiftingProperty (SSet.boundary n).ι (SSet.equivalenceCoreMap
          (rowZero.map ((pre (verticallyDiscreteAdjRowZero.counit.app X)).app (coherentNerve.obj Q)))) := by
  rw [SSet.categoricalEquivalences_iff_equivalenceCore_boundary_lifting]
  refine forall_congr' fun Q ↦ forall_congr' fun _ ↦ forall_congr' fun n ↦ ?_
  exact (HasLiftingProperty.iff_of_arrow_iso_right (SSet.boundary n).ι
    (coherentNerveRestrictionCoreArrowIso (verticallyDiscreteAdjRowZero.counit.app X) Q)).symm

attribute [local instance high + 1] nativeNerveQCatEnrichedCategory

/-- The local equivalence tests for zero row on native homs into coherent
nerves reduce to the ambient boundary lifting problems on cores. -/
theorem rowZeroNative_homs_iff_coreBoundaryLifting
    (X : CompleteSegalSpace.{u}) :
    (∀ B : SSet.QCat.{u}, SSet.categoricalEquivalences
        (rowZeroNativeEnrichedFunctor.map X (coherentNerveNativeEnrichedFunctor.obj B))) ↔
      ∀ (Q : SSet.{u}) [Q.Quasicategory] (n : ℕ),
        HasLiftingProperty (SSet.boundary n).ι (SSet.equivalenceCoreMap
          (rowZero.map ((pre (verticallyDiscreteAdjRowZero.counit.app X.obj)).app (coherentNerve.obj Q)))) :=
  (realizedVerticallyDiscreteCounit_categoricalEquivalence_iff_native_homs X).symm.trans
    (realizedVerticallyDiscreteCounit_categoricalEquivalence_iff_coreBoundaryLifting X.obj)

-- All dimensions and quasicategory targets, with the coherent nerve
-- of the walking arrow as the complete Segal source.
example :
    let A : SSet.QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
    let X := coherentNerveNativeEnrichedFunctor.obj A
    ∀ (Q : SSet.{0}) [Q.Quasicategory] (n : ℕ),
        HasLiftingProperty (SSet.boundary n).ι (SSet.equivalenceCoreMap
          (rowZero.map ((pre (verticallyDiscreteAdjRowZero.counit.app X.obj)).app (coherentNerve.obj Q)))) := by
  intro A X
  apply (rowZeroNative_homs_iff_coreBoundaryLifting X).1
  intro B
  exact (coherentNerveNative_hom_categoricalEquivalence_iff_zeroRow A B).1
    (coherentNerveNative_hom_categoricalEquivalence_of_poset (Fin 2) B)

/-- A categorical anodyne horizontal weight induces a trivial fibration
of weighted limits in the coherent nerve of any quasicategory. -/
theorem coherentNerve_horizontalRestriction_rlp_monomorphisms
    {A B Q : SSet.{u}} [Q.Quasicategory] {i : A ⟶ B}
    (hi : SSet.categoricalAnodyneExtensions i) :
    (monomorphisms SSet).rlp (horizontalRestriction (coherentNerve.obj Q) i) := by
  let e : Arrow.mk (horizontalRestriction (coherentNerve.obj Q) i) ≅
      Arrow.mk (ordinalGroupoidSingular.map ((pre i).app Q)) :=
    Arrow.isoMk (coherentNerveWeightedLimitIso B Q) (coherentNerveWeightedLimitIso A Q)
      (coherentNerveWeightedLimitIso_natural_weight i Q).symm
  exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff e).2
    (ordinalGroupoidSingular_rlp_monomorphisms hi.rlp_pre)

/-- On the transpose of a coherent nerve, restriction along every
vertical monomorphism is a categorical fibration. -/
theorem categoricalFibrations_horizontalRestriction_transpose_coherentNerve
    (Q : SSet.{u}) [Q.Quasicategory] {K L : SSet.{u}} (j : K ⟶ L) [Mono j] :
    SSet.categoricalFibrations
      (horizontalRestriction (transposeSimplicialSpace (coherentNerve.obj Q)) j) := by
  intro A B i hi
  apply (horizontalRestriction_hasLiftingProperty_iff_transpose (coherentNerve.obj Q) i j).1
  exact coherentNerve_horizontalRestriction_rlp_monomorphisms hi j inferInstance

/-- The matching maps in the vertical index of the coherent nerve of a
quasicategory lift against every categorical anodyne extension. -/
theorem categoricalFibrations_matchingMap_transpose_coherentNerve
    (Q : SSet.{u}) [Q.Quasicategory] (n : ℕ) :
    SSet.categoricalFibrations
      (matchingMap (transposeSimplicialSpace (coherentNerve.obj Q)) n) := by
  let X := transposeSimplicialSpace (coherentNerve.obj Q)
  let e : Arrow.mk (matchingMap X n) ≅ Arrow.mk (horizontalRestriction X (SSet.boundary n).ι) :=
    Arrow.isoMk (horizontalWeightedLimitStdSimplex X n).symm (Iso.refl _) (Category.comp_id _).symm
  exact (SSet.categoricalFibrations.arrow_mk_iso_iff e).2
    (categoricalFibrations_horizontalRestriction_transpose_coherentNerve Q (SSet.boundary n).ι)

-- Test a pushout-product with the walking isomorphism against the
-- matching maps for the empty boundary and the triangle boundary.
open MonoidalCategory in
example :
    let X := transposeSimplicialSpace (coherentNerve.obj (nerve (Fin 2)))
    let s := SSet.coherentIso.sourceInclusion.{0}
    let i := (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) (SSet.boundary 1).ι s).ι
    HasLiftingProperty i (matchingMap X 0) ∧ HasLiftingProperty i (matchingMap X 2) := by
  intro X s i
  let : Mono s := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have hi : SSet.categoricalAnodyneExtensions i :=
    SSet.categoricalAnodyneExtensions_pushoutObjObjι
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) (SSet.boundary 1).ι s)
      (.inr SSet.coherentIso.categoricalEquivalence_sourceInclusion)
  exact ⟨categoricalFibrations_matchingMap_transpose_coherentNerve (nerve (Fin 2)) 0 _ hi,
    categoricalFibrations_matchingMap_transpose_coherentNerve (nerve (Fin 2)) 2 _ hi⟩

end LeanFormalizations.CompleteSegalSpaces
