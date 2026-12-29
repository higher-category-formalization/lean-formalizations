module

import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryEquivalence
import LeanFormalizations.InfinityCosmos.CosmologicalHomotopyTwoCategory
import RiehlVerity.InfinityCosmos.CosmologicalAdjunctionTransport

/-!
# Regression tests for the legacy cosmological model API

The pre-existing entry points still expose the concrete zero-row and coherent-nerve
comparison and the inherited generic adjunction machinery.
-/

open CategoryTheory Bicategory
open LeanFormalizations InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces

universe u

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

example :
    HomotopyTwoCategory.IsBiequivalence rowZeroCosmologicalFunctor.{u}.homotopyTwoFunctor :=
  rowZeroHomotopyTwoFunctor_isBiequivalence

example :
    HomotopyTwoCategory.IsBiequivalence coherentNerveCosmologicalFunctor.{u}.homotopyTwoFunctor :=
  coherentNerveHomotopyTwoFunctor_isBiequivalence

example {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ X) :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom g)) ↔ Nonempty
      (Bicategory.Adjunction (ofHom (rowZeroOnCompleteSegalSpaces.map f))
        (ofHom (rowZeroOnCompleteSegalSpaces.map g))) :=
  rowZero_nonempty_adjunction_iff f g

example {X Y : SSet.QCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X) :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom g)) ↔ Nonempty
      (Bicategory.Adjunction (ofHom (coherentNerveOnQCat.map f))
        (ofHom (coherentNerveOnQCat.map g))) :=
  coherentNerve_nonempty_adjunction_iff f g
