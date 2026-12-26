module

import LeanFormalizations.Quasicategories.ContravariantBoundaryDetection
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import all LeanFormalizations.Quasicategories.RightFibrationSliceLocalizationTests

open CategoryTheory Limits MorphismProperty

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory RightFibrationCategory.Contravariant

-- Over the walking arrow the terminal endpoint passes every boundary test.
private theorem terminalEndpoint_lifts (n : ℕ) :
    HasLiftingProperty (SSet.boundary n).ι
      ((boundaryDetector B).obj (Arrow.mk face)).hom.left :=
  (equivalences_iff_boundary_lifts B (Arrow.mk face)).1
    (isIso_sliceComponents_map_of_rightAnodyne face rightAnodyneExtensions_terminalEndpoint) n

-- The initial endpoint over the same base fails the test.
private theorem initialEndpoint_fails : ¬ (monomorphisms SSet).rlp
    ((boundaryDetector B).obj (Arrow.mk inclusionRF.hom)).hom.left := by
  intro h
  have hw : equivalences B inclusionRF.hom :=
    (equivalences_iff_rlp_boundaryDetector B (Arrow.mk inclusionRF.hom)).2 h
  exact initial_not_inverted hw

-- Both ends of an arrow in the filtered diagram are allowed to vary.
private noncomputable def preservesCocone {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ Arrow (Over B)} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((boundaryDetector B).mapCocone c) := by
  have := preservesColimitsOfShape_boundaryDetector (J := J) B
  exact isColimitOfPreserves _ hc

end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
