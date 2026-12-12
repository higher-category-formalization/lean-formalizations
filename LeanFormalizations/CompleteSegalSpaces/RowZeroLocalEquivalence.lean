module

public import LeanFormalizations.CompleteSegalSpaces.RealizedRowZeroCounit

import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensor
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalSimplicialCotensor
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Zero row is a local equivalence on complete Segal spaces

A complete Segal target has categorical fibrations as matching maps
in the vertical index. Reedy lifting in that index applies to the
pushout product of the vertical-discreteness counit and a vertically
discrete monomorphism. The adjunctions therefore give lifting against
all monomorphisms on the zero row of precomposition. This implies
categorical equivalence on the entire native simplicial hom.

See Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.3.8(ii),
C.5.4–6 and E.2.2(i) with the adjunction (E.2.3).
-/

public section

open CategoryTheory MonoidalClosed MorphismProperty
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {X Y Z : BisimplicialSet.{u}} {A B : SSet.{u}}

/-- Restriction along a vertical monomorphism in a complete Segal
space is a categorical fibration of horizontal simplicial sets. -/
theorem categoricalFibrations_horizontalRestriction_transpose_of_isCompleteSegalSpaceSpec
    (hY : IsCompleteSegalSpaceSpec Y) (j : A ⟶ B) [Mono j] :
    SSet.categoricalFibrations (horizontalRestriction (transposeSimplicialSpace Y) j) := by
  let : SSet.Quasicategory (horizontalWeightedLimit (transposeSimplicialSpace Y) A) :=
    quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hY.1 A
  exact SSet.categoricalFibrations_of_quasicategoryIsofibrations
    (((isCompleteSegalSpaceSpec_iff_transpose_isofibrations Y).1 hY).2 j)

/-- The actual matching maps in the vertical index of a complete
Segal space are categorical fibrations. -/
theorem categoricalFibrations_matchingMap_transpose_of_isCompleteSegalSpaceSpec
    (hY : IsCompleteSegalSpaceSpec Y) (n : ℕ) :
    SSet.categoricalFibrations (matchingMap (transposeSimplicialSpace Y) n) := by
  let W := transposeSimplicialSpace Y
  let e : Arrow.mk (matchingMap W n) ≅ Arrow.mk (horizontalRestriction W (SSet.boundary n).ι) :=
    Arrow.isoMk (horizontalWeightedLimitStdSimplex W n).symm (Iso.refl _) (Category.comp_id _).symm
  exact (SSet.categoricalFibrations.arrow_mk_iso_iff e).2
    (categoricalFibrations_horizontalRestriction_transpose_of_isCompleteSegalSpaceSpec
      hY (SSet.boundary n).ι)

/-- The vertical-discreteness counit of any Reedy fibrant simplicial
space lifts against the terminal projection of any complete Segal space. -/
theorem hasLiftingProperty_terminal_verticallyDiscreteCounit
    (hX : IsReedyFibrant X) (hY : IsCompleteSegalSpaceSpec Y) :
    HasLiftingProperty (verticallyDiscreteAdjRowZero.counit.app X) (Limits.terminal.from Y) :=
  hasLiftingProperty_terminal_of_horizontalColumn
    (categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hX)
    (categoricalFibrations_matchingMap_transpose_of_isCompleteSegalSpaceSpec hY)

/-- Restriction into a complete Segal space along a map categorical
anodyne on columns lifts every simplicial monomorphism after taking zero row. -/
theorem rlp_monomorphisms_rowZero_pre_of_horizontalColumn {i : X ⟶ Z}
    (hi : ∀ n, SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map i))
    (hY : IsCompleteSegalSpaceSpec Y) :
    (monomorphisms SSet).rlp (rowZero.map ((pre i).app Y)) := by
  intro A B j hj
  let : Mono j := hj
  apply (hasLiftingProperty_pushoutProduct_verticallyDiscrete_iff_rowZero_pre i j Y).1
  exact hasLiftingProperty_terminal_of_horizontalColumn
    (categoricalAnodyneExtensions_horizontalColumn_pushoutProduct hi j)
    (categoricalFibrations_matchingMap_transpose_of_isCompleteSegalSpaceSpec hY)

/-- The zero row of precomposition along the actual counit has the right
lifting property against every monomorphism. Only Reedy fibrancy is needed
at the source. -/
theorem rlp_monomorphisms_rowZero_pre_verticallyDiscreteCounit
    (hX : IsReedyFibrant X) (hY : IsCompleteSegalSpaceSpec Y) :
    (monomorphisms SSet).rlp
      (rowZero.map ((pre (verticallyDiscreteAdjRowZero.counit.app X)).app Y)) :=
  rlp_monomorphisms_rowZero_pre_of_horizontalColumn
    (categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hX) hY

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- The native zero-row hom map itself lifts every simplicial monomorphism. -/
theorem rlp_monomorphisms_rowZeroNative_hom (X Y : CompleteSegalSpace.{u}) :
    (monomorphisms SSet).rlp (rowZeroNativeEnrichedFunctor.map X Y) := by
  change (monomorphisms SSet).rlp (rowZeroSimplicialHomMap X.obj Y.obj)
  rw [rowZeroSimplicialHomMap_eq_preCounit, (monomorphisms SSet).rlp.cancel_right_of_respectsIso]
  exact rlp_monomorphisms_rowZero_pre_verticallyDiscreteCounit X.property.1.1 Y.property

/-- Zero row induces a categorical equivalence on the native hom
quasicategory for every pair of complete Segal spaces. This is the
local equivalence condition of Riehl–Verity 1.3.8(ii) for E.2.2(i). -/
theorem rowZeroNative_hom_categoricalEquivalence (X Y : CompleteSegalSpace.{u}) :
    SSet.categoricalEquivalences (rowZeroNativeEnrichedFunctor.map X Y) :=
  (rowZeroNative_hom_categoricalEquivalence_iff_preCounit X Y).2
    (SSet.categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_rowZero_pre_verticallyDiscreteCounit X.property.1.1 Y.property))

-- Use the walking isomorphism as the source and its native interval
-- cotensor as the target. Check both boundary lifts and an actual section
-- of the comparison on the whole hom quasicategory.
example :
    let X := coherentNerveOnQCat.obj (⟨SSet.coherentIso, inferInstance⟩ : SSet.QCat.{0})
    let Y := completeSegalSpaceCotensorObj (Δ[1] : SSet.{0}) X
    let r := rowZero.map ((pre (verticallyDiscreteAdjRowZero.counit.app X.obj)).app Y.obj)
    HasLiftingProperty (SSet.boundary 0).ι r ∧ HasLiftingProperty (SSet.boundary 2).ι r ∧
      IsSplitEpi (rowZeroNativeEnrichedFunctor.map X Y) ∧
      SSet.categoricalEquivalences (rowZeroCosmologicalFunctor.enriched.map X Y) := by
  intro X Y r
  have h := rlp_monomorphisms_rowZero_pre_verticallyDiscreteCounit X.property.1.1 Y.property
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms
    (rlp_monomorphisms_rowZeroNative_hom X Y)
  exact ⟨h _ inferInstance, h _ inferInstance, IsSplitEpi.mk' ⟨s, hs⟩,
    rowZeroNative_hom_categoricalEquivalence X Y⟩

end LeanFormalizations.CompleteSegalSpaces
