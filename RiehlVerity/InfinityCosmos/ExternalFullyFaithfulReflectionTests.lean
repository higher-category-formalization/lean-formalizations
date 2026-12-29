module

import RiehlVerity.InfinityCosmos.ExternalFullyFaithfulReflection
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import RiehlVerity.InfinityCosmos.FullyFaithfulComma

open CategoryTheory Bicategory SimplicialCategory SSet
open scoped Bicategory Simplicial

universe u v

namespace LeanFormalizations.ExternalFullyFaithfulReflectionTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces DiagramLimits SimplicialCotensor

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J : SSet.{v}) {A B X : C}
    (f : A ⟶ B) (r : B ⟶ A)
    {d : of X ⟶ diagrams K J A} {s : of X ⟶ of A}

private theorem limit (a : Bicategory.Adjunction (ofHom r) (ofHom f))
    (hf : ∀ Y : C, Nonempty (hFunPostcomp Y f).FullyFaithful)
    (ρ : s ≫ constant K J A ⟶ d) :
    IsLimit K J A d s ρ ↔
      IsLimit K J B (d ≫ (action (K.cotensor J)).map (ofHom f)) (s ≫ ofHom f)
        (mapCone K J (ofHom f) ρ) :=
  ⟨fun h ↦ h.mapRightAdjoint a, isLimit_of_mapCone K J f
    (fun Y ↦ (fullyFaithful_postcomp_iff_hFunPostcomp K f Y).mpr (hf Y)) ρ⟩

private theorem colimit (a : Bicategory.Adjunction (ofHom f) (ofHom r))
    (hf : ∀ Y : C, Nonempty (hFunPostcomp Y f).FullyFaithful)
    (η : d ⟶ s ≫ constant K J A) :
    IsColimit K J A d s η ↔
      IsColimit K J B (d ≫ (action (K.cotensor J)).map (ofHom f)) (s ≫ ofHom f)
        (mapCocone K J (ofHom f) η) :=
  ⟨fun h ↦ h.mapLeftAdjoint a, isColimit_of_mapCocone K J f
    (fun Y ↦ (fullyFaithful_postcomp_iff_hFunPostcomp K f Y).mpr (hf Y)) η⟩

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private theorem rowZero {P Q : CompleteSegalSpace.{u}} (p : P ⟶ Q) :
    (∀ X : CompleteSegalSpace.{u}, Nonempty (postcomp (of X) (ofHom p)).FullyFaithful) ↔
    ∀ Y : QCat.{u}, Nonempty
      (postcomp (of Y) (ofHom (rowZeroOnCompleteSegalSpaces.map p))).FullyFaithful := by
  rw [← rowZeroEnrichedUnderlying_map]
  exact fullyFaithful_cosmological_iff _ rowZeroCosmologicalFunctor
    rowZeroCosmologicalFunctor_isBiequivalence.fullyFaithful_mapFunctor p

private theorem coherent {P Q : QCat.{u}} (p : P ⟶ Q) :
    (∀ X : QCat.{u}, Nonempty (postcomp (of X) (ofHom p)).FullyFaithful) ↔
    ∀ Y : CompleteSegalSpace.{u}, Nonempty
      (postcomp (of Y) (ofHom (coherentNerveOnQCat.map p))).FullyFaithful := by
  rw [← coherentNerveEnrichedUnderlying_map]
  exact fullyFaithful_cosmological_iff _ coherentNerveCosmologicalFunctor
    coherentNerveCosmologicalFunctor_isBiequivalence.fullyFaithful_mapFunctor p

private theorem boundary :
    let I : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let T : QCat.{0} := ⟨Limits.terminal SSet, (quasicategory_iff_of_isTerminal (𝟙 _) Limits.terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let p : I ⟶ T := ObjectProperty.homMk (Limits.terminal.from coherentIso)
    ∀ X : QCat.{0}, Nonempty (postcomp (of X)
      ((action (quasicategoryInfinityCosmos.cotensor (∂Δ[2] : SSet))).map (ofHom p))).FullyFaithful := by
  intro I T p
  have hp : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).mp
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  apply fullyFaithful_cotensor
  intro X
  let := isEquivalence_postcomp quasicategoryInfinityCosmos hp X
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

end

end LeanFormalizations.ExternalFullyFaithfulReflectionTests
