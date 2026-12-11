module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveSimplicialCotensor
public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalInfinityCosmos
public import LeanFormalizations.CompleteSegalSpaces.ModelEnrichedComparison
public import LeanFormalizations.InfinityCosmos.CosmologicalFunctor
public import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos

import LeanFormalizations.CompleteSegalSpaces.ModelProducts
import LeanFormalizations.CompleteSegalSpaces.ModelPullbacks
import LeanFormalizations.CompleteSegalSpaces.ModelTowers
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Coherent nerve as a cosmological functor

The coherent nerve on quasicategories preserves cosmological limits and
chosen isofibrations, as in Riehl–Verity, *Elements of ∞-Category Theory*,
Definition 1.3.1 and E.2.2(ii). Its hom maps are the canonical coherent-nerve
comparisons out of the native quasicategory enrichment.
-/

@[expose] public section

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed Opposite SimplicialCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces
open InfinityCosmos

attribute [local instance] completeSegalSpaceRowZeroEnrichedOrdinary completeSegalSpaceRowZeroEnrichedCategory

-- Select the source of the native quasicategory ∞-cosmos. The cartesian
-- closed instance appears explicitly in the imported comparison proofs.
local instance (priority := high + 1) nativeNerveQCatEnrichment : SimplicialCategory SSet.QCat.{u} :=
  @instEnrichedOrdinaryCategoryFullSubcategory SSet.{u} _ _ SSet.{u} _
    SimplicialObject.instSimplicialCategorySSet SSet.Quasicategory

local instance (priority := high + 1) nativeNerveQCatEnrichedCategory :
    EnrichedCategory SSet.{u} SSet.QCat.{u} :=
  nativeNerveQCatEnrichment.toEnrichedCategory

set_option backward.isDefEq.respectTransparency false in
/-- The restricted coherent nerve with Mathlib's native simplicial
quasicategory enrichment as its source. -/
noncomputable def coherentNerveNativeEnrichedFunctor :
    EnrichedFunctor SSet.{u} SSet.QCat.{u} CompleteSegalSpace.{u} where
  obj := coherentNerveOnQCat.obj
  map A B := coherentNerveSimplicialHomMap A.obj B.obj
  map_id A :=
    @EnrichedFunctor.map_id SSet.{u} _ _ _ qCatCartesianEnrichedCategory _
      completeSegalSpaceRowZeroEnrichedCategory coherentNerveOnQCatEnrichedFunctor A
  map_comp A B D := by
    change (@eComp SSet.{u} _ _ SSet.{u} SimplicialObject.instEnrichedCategorySSet A.obj B.obj D.obj) ≫
      coherentNerveSimplicialHomMap A.obj D.obj = _
    exact (congrArg (· ≫ coherentNerveSimplicialHomMap A.obj D.obj)
      (SSet.eComp_eq_monoidalClosed_comp A.obj B.obj D.obj)).trans
      (@EnrichedFunctor.map_comp SSet.{u} _ _ _ qCatCartesianEnrichedCategory _
        completeSegalSpaceRowZeroEnrichedCategory coherentNerveOnQCatEnrichedFunctor A B D)

set_option backward.isDefEq.respectTransparency false in
/-- The native enriched coherent nerve acts on vertices by its ordinary map. -/
theorem coherentNerveEnrichedUnderlying_map {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    (underlyingFunctor coherentNerveNativeEnrichedFunctor).map f = coherentNerveOnQCat.map f := by
  change (eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f ≫ coherentNerveNativeEnrichedFunctor.map A B) = _
  exact (Equiv.symm_apply_eq _).2 (coherentNerveOnQCatEnrichedFunctor_map_vertex f)

set_option backward.isDefEq.respectTransparency false in
/-- The natural comparison with the ordinary coherent nerve is the identity
on each object. -/
noncomputable def coherentNerveEnrichedUnderlyingIso :
    underlyingFunctor coherentNerveNativeEnrichedFunctor ≅ coherentNerveOnQCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using coherentNerveEnrichedUnderlying_map f)

set_option backward.isDefEq.respectTransparency false in
/-- The native coherent nerve preserves all cosmological limits and sends
quasicategory isofibrations to Reedy fibrations. -/
noncomputable def coherentNerveCosmologicalFunctor :
    CosmologicalFunctor quasicategoryInfinityCosmos.{u} completeSegalSpaceInfinityCosmos.{u} where
  enriched := coherentNerveNativeEnrichedFunctor
  preservesIsofibrations := by
    intro A B f hf
    change IsReedyFibration ((underlyingFunctor coherentNerveNativeEnrichedFunctor).map f).hom
    rw [coherentNerveEnrichedUnderlying_map]
    change IsReedyFibration (coherentNerve.map f.hom)
    let : SSet.Quasicategory B.obj := B.property
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hf
  preservesTerminal := by
    let := coherentNerveOnQCat_preservesProducts.{u} PEmpty.{1}
    exact preservesLimitsOfShape_of_natIso coherentNerveEnrichedUnderlyingIso.symm
  preservesProducts J := by
    let := coherentNerveOnQCat_preservesProducts.{u} J
    exact preservesLimitsOfShape_of_natIso coherentNerveEnrichedUnderlyingIso.symm
  preservesPullback f g h := by
    let : PreservesLimit (cospan f g) coherentNerveOnQCat :=
      coherentNerveOnQCat_preservesPullbackOfIsofibration f g h
    exact preservesLimit_of_natIso (cospan f g) coherentNerveEnrichedUnderlyingIso.symm
  preservesTower F h := by
    let : PreservesLimit F coherentNerveOnQCat :=
      coherentNerveOnQCat_preservesLimitIsofibrationTower F h
    exact preservesLimit_of_natIso F coherentNerveEnrichedUnderlyingIso.symm
  preservesCotensor W A X := (coherentNerveOnQCatSimplicialCotensor W A).isIso_comparison X

-- The image of interval evaluation on the walking arrow recovers the
-- original evaluation under the canonical retraction of the hom map.
set_option backward.isDefEq.respectTransparency false in
example :
    let W := (Δ[1] : SSet.{0})
    let A : SSet.QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
    let F := coherentNerveCosmologicalFunctor.{0}
    let T := F.mapCotensor W A
    IsIso (cotensorComparison T.eval (F.enriched.obj A)) ∧
      T.eval ≫ coherentNerveSimplicialHomRetraction ((ihom W).obj A.obj) A.obj =
        exponentialCotensorEval W A.obj := by
  intro W A F T
  refine ⟨T.isIso_comparison _, ?_⟩
  let Q := (ihom W).obj A.obj
  let v : W ⟶ (ihom Q).obj A.obj := exponentialCotensorEval W A.obj
  change (v ≫ coherentNerveSimplicialHomMap Q A.obj) ≫
    coherentNerveSimplicialHomRetraction Q A.obj = v
  rw [Category.assoc, coherentNerveSimplicialHomMap_comp_retraction]
  exact Category.comp_id v

end LeanFormalizations.CompleteSegalSpaces
