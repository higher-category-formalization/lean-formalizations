module

import RiehlVerity.InfinityCosmos.TerminalMappingSpace
import all RiehlVerity.InfinityCosmos.EligibleAdjunctionRepresentativesTests
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

/-! The direction of arrows in the comma object and both native changes of model. -/

open CategoryTheory Limits Bicategory SSet SimplicialCategory

universe u

namespace LeanFormalizations.InfinityCosmos.TerminalMappingSpaceTests

open TerminalMappingSpace HomotopyTwoCategory CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

section

open EligibleAdjunctionRepresentativesTests

private noncomputable abbrev K := quasicategoryInfinityCosmos.{0}
private noncomputable abbrev z : point ⟶ interval := pick x
private noncomputable abbrev o : point ⟶ interval := pick y

/-- There is no possible contraction center for the reverse direction in [1]. -/
theorem noCenter (s : point ⟶ comma K o z) : False := by
  have e (f : point ⟶ point) (b : point ⟶ interval) :
      ofHom (f ≫ b) = ofHom b := by
    change ofHom f ≫ ofHom b = ofHom b
    rw [EligibleAdjunctionRepresentativesTests.unique (ofHom f), Category.id_comp]
  apply noReverse
  have c := (α_ (ofHom s) (ofHom (commaP0 K o z)) (ofHom o)).hom ≫
    ofHom s ◁ commaCell K o z ≫ (α_ (ofHom s) (ofHom (commaP1 K o z)) (ofHom z)).inv
  exact eqToHom (e (s ≫ commaP0 K o z) o).symm ≫ c ≫ eqToHom (e (s ≫ commaP1 K o z) z)

end

section

local notation "K" => completeSegalSpaceInfinityCosmos
local notation "L" => quasicategoryInfinityCosmos
local notation "F" => rowZeroCosmologicalFunctor
local notation "G" => underlyingFunctor (CosmologicalFunctor.enriched F)

theorem row {T A : CompleteSegalSpace.{u}} (hT : IsTerminal T) (a t : T ⟶ A)
    (H : IsTerminalElement hT (ofHom t)) :
    let e := (F).commaIso a t
    let X := mappingSpace K hT a t
    let Y := comma L ((G).map a) ((G).map t)
    ∃ d : SplitFiberHomotopy K (hT.from X),
      ∃ ht : IsTerminal ((G).obj T), ∃ d' : SplitFiberHomotopy L (ht.from Y),
        d'.sectionMap = (G).map d.sectionMap ≫ e.hom ∧
        d'.homotopy = e.inv ≫ ((G).map d.homotopy ≫ ((F).cotensorIso coherentIso X).hom) ≫
          ((L).cotensor coherentIso ((G).obj X)).postcompose ((L).cotensor coherentIso Y) e.hom := by
  obtain ⟨⟨s⟩, h⟩ := contraction K hT a t H
  obtain ⟨d, _⟩ := h s
  exact ⟨d, transport K hT a t F d⟩

end

section

local notation "K" => quasicategoryInfinityCosmos
local notation "L" => completeSegalSpaceInfinityCosmos
local notation "F" => coherentNerveCosmologicalFunctor
local notation "G" => underlyingFunctor (CosmologicalFunctor.enriched F)

theorem nerve {T A : QCat.{u}} (hT : IsTerminal T) (a t : T ⟶ A)
    (H : IsTerminalElement hT (ofHom t)) :
    let e := (F).commaIso a t
    let X := mappingSpace K hT a t
    let Y := comma L ((G).map a) ((G).map t)
    ∃ d : SplitFiberHomotopy K (hT.from X),
      ∃ ht : IsTerminal ((G).obj T), ∃ d' : SplitFiberHomotopy L (ht.from Y),
        d'.sectionMap = (G).map d.sectionMap ≫ e.hom ∧
        d'.homotopy = e.inv ≫ ((G).map d.homotopy ≫ ((F).cotensorIso coherentIso X).hom) ≫
          ((L).cotensor coherentIso ((G).obj X)).postcompose ((L).cotensor coherentIso Y) e.hom := by
  obtain ⟨⟨s⟩, h⟩ := contraction K hT a t H
  obtain ⟨d, _⟩ := h s
  exact ⟨d, transport K hT a t F d⟩

end

end LeanFormalizations.InfinityCosmos.TerminalMappingSpaceTests
