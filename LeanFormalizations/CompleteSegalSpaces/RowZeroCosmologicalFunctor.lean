module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalInfinityCosmos
public import LeanFormalizations.CompleteSegalSpaces.RowZeroEnrichedFunctor
public import LeanFormalizations.InfinityCosmos.CosmologicalFunctor
public import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos

import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import LeanFormalizations.CompleteSegalSpaces.ModelProducts
import LeanFormalizations.CompleteSegalSpaces.ModelPullbacks
import LeanFormalizations.CompleteSegalSpaces.ModelTowers
import LeanFormalizations.CompleteSegalSpaces.RowZeroIsofibrations
import LeanFormalizations.CompleteSegalSpaces.RowZeroSimplicialCotensor
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Zero row as a cosmological functor

Taking zero row from complete Segal spaces to quasicategories preserves the
cosmological limits and chosen isofibrations, as in Riehl–Verity, *Elements
of ∞-Category Theory*, Definition 1.3.1 and E.2.2(i). The hom action is the
original zero-row exponential comparison, with the native target enrichment.
-/

@[expose] public section

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed Opposite SimplicialCategory
open scoped Simplicial

universe u

namespace LeanFormalizations
open InfinityCosmos

namespace CompleteSegalSpaces

attribute [local instance] completeSegalSpaceRowZeroEnrichedOrdinary completeSegalSpaceRowZeroEnrichedCategory

-- Both enrichments use exponential hom objects. Select the native target
-- composition, while using the cartesian closed enrichment explicitly to reuse its proofs.
local instance (priority := high + 1) nativeQCatEnrichment : SimplicialCategory SSet.QCat.{u} :=
  @instEnrichedOrdinaryCategoryFullSubcategory SSet.{u} _ _ SSet.{u} _
    SimplicialObject.instSimplicialCategorySSet SSet.Quasicategory

local instance (priority := high + 1) : EnrichedCategory SSet.{u} SSet.QCat.{u} :=
  nativeQCatEnrichment.toEnrichedCategory

set_option backward.isDefEq.respectTransparency false in
/-- The canonical enriched zero-row action with Mathlib's native
quasicategory enrichment as its target. -/
noncomputable def rowZeroNativeEnrichedFunctor :
    EnrichedFunctor SSet.{u} CompleteSegalSpace.{u} SSet.QCat.{u} where
  obj := rowZeroOnCompleteSegalSpaces.obj
  map X Y := rowZeroSimplicialHomMap X.obj Y.obj
  map_id X :=
    @EnrichedFunctor.map_id SSet.{u} _ _ _ completeSegalSpaceRowZeroEnrichedCategory _
      qCatCartesianEnrichedCategory rowZeroOnCompleteSegalSpacesEnrichedFunctor X
  map_comp X Y Z := by
    change _ = (rowZeroSimplicialHomMap X.obj Y.obj ⊗ₘ rowZeroSimplicialHomMap Y.obj Z.obj) ≫
      @eComp SSet.{u} _ _ SSet.{u} SimplicialObject.instEnrichedCategorySSet
        (rowZero.obj X.obj) (rowZero.obj Y.obj) (rowZero.obj Z.obj)
    exact (@EnrichedFunctor.map_comp SSet.{u} _ _ _ completeSegalSpaceRowZeroEnrichedCategory _
      qCatCartesianEnrichedCategory rowZeroOnCompleteSegalSpacesEnrichedFunctor X Y Z).trans
        (congrArg ((rowZeroSimplicialHomMap X.obj Y.obj ⊗ₘ rowZeroSimplicialHomMap Y.obj Z.obj) ≫ ·)
          (SSet.eComp_eq_monoidalClosed_comp (rowZero.obj X.obj) (rowZero.obj Y.obj)
            (rowZero.obj Z.obj)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The native enriched functor recovers the ordinary zero-row map on vertices. -/
theorem rowZeroEnrichedUnderlying_map
    {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y) :
    (underlyingFunctor rowZeroNativeEnrichedFunctor).map f = rowZeroOnCompleteSegalSpaces.map f := by
  change (eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f ≫ rowZeroNativeEnrichedFunctor.map X Y) = _
  exact (Equiv.symm_apply_eq _).2 (rowZeroOnCompleteSegalSpacesEnrichedFunctor_map_vertex f)

set_option backward.isDefEq.respectTransparency false in
/-- The underlying functor is naturally isomorphic to ordinary zero row,
with identity comparison on each object. -/
noncomputable def rowZeroEnrichedUnderlyingIso :
    underlyingFunctor rowZeroNativeEnrichedFunctor ≅ rowZeroOnCompleteSegalSpaces.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using rowZeroEnrichedUnderlying_map f)

set_option backward.isDefEq.respectTransparency false in
/-- The zero row of a chosen complete Segal space cotensor, with its mapped
evaluation, has the cotensor universal property in the native enrichment. -/
theorem rowZeroNativeEnrichedFunctor_preservesCotensor (W : SSet.{u}) (X : CompleteSegalSpace.{u})
    (Y : SSet.QCat.{u}) : IsIso (cotensorComparison
      ((completeSegalSpaceInfinityCosmos.cotensor W X).eval ≫
        rowZeroNativeEnrichedFunctor.map (completeSegalSpaceInfinityCosmos.cotensor W X).obj X) Y) := by
  let T := completeSegalSpaceCotensorObj W X
  let H := (ihom Y.obj).obj (rowZero.obj T.obj)
  let v := completeSegalSpaceCotensorEval W X ≫ rowZeroSimplicialHomMap T.obj X.obj
  change IsIso (curry ((β_ W H).hom ≫ H ◁ v ≫
    @eComp SSet.{u} _ _ SSet.{u} SimplicialObject.instEnrichedCategorySSet
      Y.obj (rowZero.obj T.obj) (rowZero.obj X.obj)))
  rw [SSet.eComp_eq_monoidalClosed_comp Y.obj (rowZero.obj T.obj) (rowZero.obj X.obj)]
  exact @SimplicialCotensor.isIso_comparison SSet.QCat.{u} _ qCatCartesianEnrichedOrdinary W
    (rowZeroOnCompleteSegalSpaces.obj X) (rowZeroOnCompleteSegalSpacesSimplicialCotensor W X) Y

set_option backward.isDefEq.respectTransparency false in
/-- The native zero-row simplicial functor preserves all cosmological limits
and sends Reedy fibrations to quasicategory isofibrations. -/
noncomputable def rowZeroCosmologicalFunctor :
    CosmologicalFunctor completeSegalSpaceInfinityCosmos.{u} quasicategoryInfinityCosmos.{u} where
  enriched := rowZeroNativeEnrichedFunctor
  preservesIsofibrations := by
    intro X Y f hf
    change SSet.quasicategoryIsofibrations ((underlyingFunctor rowZeroNativeEnrichedFunctor).map f).hom
    rw [rowZeroEnrichedUnderlying_map]
    exact rowZeroOnCompleteSegalSpaces_map_quasicategoryIsofibrations f hf
  preservesTerminal := by
    let := rowZeroOnCompleteSegalSpaces_preservesProducts.{u} PEmpty.{1}
    exact preservesLimitsOfShape_of_natIso rowZeroEnrichedUnderlyingIso.symm
  preservesProducts J := by
    let := rowZeroOnCompleteSegalSpaces_preservesProducts.{u} J
    exact preservesLimitsOfShape_of_natIso rowZeroEnrichedUnderlyingIso.symm
  preservesPullback f g h := by
    let : PreservesLimit (cospan f g) rowZeroOnCompleteSegalSpaces :=
      rowZeroOnCompleteSegalSpaces_preservesPullbackOfReedyFibration f g h
    exact preservesLimit_of_natIso (cospan f g) rowZeroEnrichedUnderlyingIso.symm
  preservesTower F h := by
    let : PreservesLimit F rowZeroOnCompleteSegalSpaces :=
      rowZeroOnCompleteSegalSpaces_preservesLimitReedyTower F h
    exact preservesLimit_of_natIso F rowZeroEnrichedUnderlyingIso.symm
  preservesCotensor := rowZeroNativeEnrichedFunctor_preservesCotensor

-- In degree zero the image flip still exchanges the two vertices. The image
-- evaluation of the simplicial interval cotensor has the native comparison.
set_option backward.isDefEq.respectTransparency false in
example :
    let X : CompleteSegalSpace.{0} :=
      ⟨constantDiscrete Bool, isCompleteSegalSpaceSpec_constantDiscrete Bool⟩
    let f : X ⟶ X := ObjectProperty.homMk
      ((SimplicialObject.const SSet.{0}).map ((SimplicialObject.const (Type 0)).map (↾Bool.not : Bool ⟶ Bool)))
    let F := rowZeroCosmologicalFunctor.{0}
    let G := underlyingFunctor F.enriched
    G.map f ≠ 𝟙 (G.obj X) ∧
      IsIso (cotensorComparison (F.mapCotensor (Δ[1] : SSet.{0}) X).eval (G.obj X)) := by
  intro X f F G
  refine ⟨?_, (F.mapCotensor (Δ[1] : SSet.{0}) X).isIso_comparison _⟩
  change (underlyingFunctor rowZeroNativeEnrichedFunctor).map f ≠ _
  rw [rowZeroEnrichedUnderlying_map]
  intro h
  exact (by decide : true ≠ false) (congrArg (fun k : G.obj X ⟶ G.obj X =>
    k.hom.app (op ⦋0⦌) false) h)

-- A limiting binary product cone remains limiting after zero row and
-- the simplicial representable of any quasicategory.
set_option backward.isDefEq.respectTransparency false in
example (X Y : CompleteSegalSpace.{0}) (B : SSet.QCat.{0}) :
    let A := Discrete.functor (fun b : Bool ↦ if b then X else Y)
    let F := rowZeroCosmologicalFunctor.{0}
    let G := underlyingFunctor F.enriched
    ∀ {c : Cone A}, IsLimit c → Nonempty (IsLimit ((eCoyoneda SSet.{0} B).mapCone (G.mapCone c))) := by
  intro A F G c hc
  let := F.preservesProducts Bool
  let : HasConicalLimitsOfShape (Discrete Bool) SSet.{0} SSet.QCat.{0} :=
    quasicategoryInfinityCosmos.products Bool
  exact ⟨F.isLimit_representable_mapCone hc B⟩

end CompleteSegalSpaces
end LeanFormalizations
