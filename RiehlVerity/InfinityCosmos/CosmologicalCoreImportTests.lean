module

import Lean
import LeanFormalizations.InfinityCosmos.CosmologicalAdjunctionTransportCore
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos

/-!
# Import tests for the model-independent cosmological functor API

The native quasicategory-cosmos specialization below uses the generic representable equivalence
API without importing either the specific comparison of models or coherent realization.
-/

open CategoryTheory Bicategory Enriched SimplicialCategory
open scoped Simplicial Bicategory

open Lean in
run_cmd do
  let loaded := (← getEnv).header.moduleNames
  for excluded in [`LeanFormalizations.CompleteSegalSpaces.CoherentRealizationProjection,
      `LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence,
      `LeanFormalizations.InfinityCosmos.CosmologicalAdjunctionTransport] do
    if loaded.contains excluded then
      throwError "unexpected import of {excluded}"

namespace LeanFormalizations.InfinityCosmos.CosmologicalCoreImportTests

open HomotopyTwoCategory

universe v u w

/-- Postcomposition by an actual isomorphism of quasicategories acts by an equivalence
on the actual representable homotopy category. -/
theorem qcat_isEquivalence_postcomp {X Y : SSet.QCat.{v}}
    (f : X ⟶ Y) [IsIso f] (T : SSet.QCat.{v}) :
    (postcomp (of T) (ofHom f)).IsEquivalence :=
  isEquivalence_postcomp quasicategoryInfinityCosmos (IsRepresentableEquivalence.of_isIso f) T

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  {K : InfinityCosmos C} {L : InfinityCosmos D} {F : CosmologicalFunctor K L}

/-- Test the actual map on a specified 2-cell with its transported endpoints, not just
the existence of a homotopy 2-functor. -/
theorem native_cell {X Y : C} {f g : of X ⟶ of Y} (α : f ⟶ g) :
    twoCellEquiv (X := F.enriched.obj X) (Y := F.enriched.obj Y)
      (F.homotopyTwoFunctor.map₂ α) =
      eqToHom (homFunctor_obj_map F.enriched f) ≫
        (SSet.mapHomotopyCategory (F.enriched.map X Y)).map (twoCellEquiv α) ≫
          eqToHom (homFunctor_obj_map F.enriched g).symm :=
  F.homotopyTwoFunctor_map₂ α

/-- Exercise the old exact types through the light entry point. -/
theorem literal_adjunction_iff (hF : F.IsBiequivalence) {X Y : C}
    (f : X ⟶ Y) (g : Y ⟶ X) :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom g)) ↔
      Nonempty (Bicategory.Adjunction (ofHom ((underlyingFunctor F.enriched).map f))
        (ofHom ((underlyingFunctor F.enriched).map g))) :=
  hF.nonempty_adjunction_iff (ofHom f) (ofHom g)

end LeanFormalizations.InfinityCosmos.CosmologicalCoreImportTests
