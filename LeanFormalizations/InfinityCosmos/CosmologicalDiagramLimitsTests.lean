module

import LeanFormalizations.InfinityCosmos.CosmologicalDiagramLimits
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveCosmologicalFunctor

open CategoryTheory Bicategory Enriched SimplicialCategory
open scoped Bicategory Simplicial

namespace LeanFormalizations.CosmologicalDiagramLimitsTests

open InfinityCosmos HomotopyTwoCategory DiagramLimits SimplicialCotensor
open CompleteSegalSpaces SSet

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

noncomputable section

private abbrev srcCosmos : InfinityCosmos QCat.{0} := quasicategoryInfinityCosmos
private abbrev nerveF := coherentNerveCosmologicalFunctor.{0}

open scoped MonoidalCategory in
private abbrev unitWeight : SSet.{0} := 𝟙_ _

/-- The source diagonal for the unit weight has an actual inverse: evaluation
along the identity from the chosen cotensor to the unit cotensor. -/
private def unitDiagonalIso (A : QCat.{0}) : A ≅ (srcCosmos.cotensor unitWeight A).obj := by
  let U := unit A
  let T := srcCosmos.cotensor unitWeight A
  change U.obj ≅ T.obj
  exact
    { hom := U.restrict T (𝟙 unitWeight)
      inv := T.restrict U (𝟙 unitWeight)
      hom_inv_id := by rw [← restrict_comp, Category.id_comp, restrict_id]
      inv_hom_id := by rw [← restrict_comp, Category.id_comp, restrict_id] }

private def sourceEquivalence (A : QCat.{0}) :
    Bicategory.Equivalence (of A) (diagrams srcCosmos unitWeight A) := by
  have h : (unitDiagonalIso A).hom = (srcCosmos.cotensor unitWeight A).diagonal := by
    change (unit A).restrict (srcCosmos.cotensor unitWeight A) (𝟙 unitWeight) =
      (unit A).restrict (srcCosmos.cotensor unitWeight A) (CartesianMonoidalCategory.toUnit unitWeight)
    rw [CartesianMonoidalCategory.toUnit_unit]
  let : IsIso (srcCosmos.cotensor unitWeight A).diagonal :=
    h ▸ (inferInstance : IsIso (unitDiagonalIso A).hom)
  exact equivalenceOfRepresentableEquivalence srcCosmos
    (IsRepresentableEquivalence.of_isIso (srcCosmos.cotensor unitWeight A).diagonal)

set_option maxHeartbeats 720000 in
/-- A concrete source limit is the restricted counit of the unit diagonal's
adjoint equivalence. The coherent nerve transports this actual cone at
any parameter, including the identity family. -/
example (A P : QCat.{0}) (d : of P ⟶ diagrams srcCosmos unitWeight A) :
    let a : Bicategory.Adjunction (constant srcCosmos unitWeight A) (sourceEquivalence A).inv :=
      (sourceEquivalence A).adj
    IsLimit completeSegalSpaceInfinityCosmos unitWeight (nerveF.enriched.obj A)
      (nerveF.mapLimitDiagram unitWeight A d)
      (ofHom ((underlyingFunctor nerveF.enriched).map (d ≫ (sourceEquivalence A).inv)))
      (nerveF.mapLimitCone unitWeight A
        ((α_ d (sourceEquivalence A).inv (constant srcCosmos unitWeight A)).hom ≫
          d ◁ a.counit ≫ (ρ_ d).hom)) := by
  intro a
  exact nerveF.isLimit_mapLimitCone unitWeight A (isLimit_of_adjunction a d)

example (A : QCat.{0}) :
    nerveF.mapLimitDiagram unitWeight A (𝟙 (diagrams srcCosmos unitWeight A)) =
      ofHom (nerveF.cotensorIso unitWeight A).hom :=
  nerveF.mapLimitDiagram_id unitWeight A

end

end LeanFormalizations.CosmologicalDiagramLimitsTests
