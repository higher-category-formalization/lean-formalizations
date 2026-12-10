module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveSegal
public import LeanFormalizations.InfinityCosmos.LeibnizIsofibrations

import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Reedy fibrancy and completeness for the coherent nerve

For a simplicial set whose terminal projection is a categorical fibration,
the coherent nerve satisfies the Reedy, Segal, and completeness lifting
conditions of Riehl–Verity E.2.1. Reedy fibrancy uses the pushout-products
of horizontal boundaries with realized vertical horns. Completeness
uses the corresponding Leibniz lifting at the coherent source.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- A simplicial set with the right lifting property against categorical
anodyne maps has a Reedy-fibrant coherent nerve. -/
theorem coherentNerve_isReedyFibrant_of_categoricalFibrant
    (A : SSet.{u}) (hA : categoricalFibrations (terminal.from A)) :
    IsReedyFibrant (coherentNerve.obj A) := by
  apply (coherentNerve_isReedyFibrant_iff A).2
  intro n
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro X Y f hf
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hf
  obtain ⟨d, ⟨i⟩⟩ := hf
  apply (ordinalGroupoidAdjunction.hasLiftingProperty_iff _ _).1
  let e : Arrow.mk (ordinalGroupoidRealization.{u}.map (horn (d + 1) i).ι) ≅
      Arrow.mk (ordinalGroupoidHorn (d + 1) i).ι :=
    Arrow.isoMk (ordinalGroupoidRealizationHornIso i)
      (ordinalGroupoidRealizationStdSimplexIso.app ⦋d + 1⦌)
      (ordinalGroupoidRealizationHornIso_hom_ι i)
  apply (HasLiftingProperty.iff_of_arrow_iso_left e _).2
  let pushout := Functor.PushoutObjObj.ofHasPushout
    (curriedTensor SSet.{u}) (boundary n).ι (ordinalGroupoidHorn (d + 1) i).ι
  let pullback := Functor.PullbackObjObj.ofIsTerminal
    MonoidalClosed.internalHom (boundary n).ι (terminal.from A) terminalIsTerminal
  exact (internalHomAdjunction₂.hasLiftingProperty_iff pushout pullback).1
    (hA _ (categoricalAnodyneExtensions_ordinalGroupoidHorn_pushoutProduct i pushout))

/-- The coherent nerve of a simplicial set fibrant for categorical fibrations
satisfies the Segal-space condition. -/
theorem coherentNerve_isSegalSpace_of_categoricalFibrant
    (A : SSet.{u}) (hA : categoricalFibrations (terminal.from A)) :
    IsSegalSpace (coherentNerve.obj A) := by
  let hp : quasicategoryIsofibrations (terminal.from A) :=
    categoricalFibrations_le_quasicategoryIsofibrations _ hA
  let : Quasicategory A := (quasicategory_iff_innerFibration A).2
    ((quasicategoryIsofibrations_iff _).1 hp).1
  exact (coherentNerve_isSegalSpace_iff_isReedyFibrant A).2
    (coherentNerve_isReedyFibrant_of_categoricalFibrant A hA)

/-- For a simplicial set fibrant for categorical fibrations, the coherent
nerve's restriction along the source of the walking isomorphism is a
simplicial trivial fibration. -/
theorem coherentNerve_coherentSourceRestriction_rlp_monomorphisms
    (A : SSet.{u}) (hA : categoricalFibrations (terminal.from A)) :
    (monomorphisms SSet).rlp
      (horizontalRestriction (coherentNerve.obj A) coherentIso.sourceInclusion.{u}) := by
  let e : Arrow.mk (horizontalRestriction (coherentNerve.obj A) coherentIso.sourceInclusion.{u}) ≅
      Arrow.mk (ordinalGroupoidSingular.map ((pre coherentIso.sourceInclusion.{u}).app A)) :=
    Arrow.isoMk (coherentNerveWeightedLimitIso coherentIso A)
      (coherentNerveWeightedLimitIso Δ[0] A)
      (coherentNerveWeightedLimitIso_natural_weight coherentIso.sourceInclusion.{u} A).symm
  have h : (monomorphisms SSet).rlp ((pre coherentIso.sourceInclusion.{u}).app A) :=
    rlp_monomorphisms_leibnizCotensor_coherentSource_of_categoricalFibration hA
      (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom
        coherentIso.sourceInclusion.{u} (terminal.from A) terminalIsTerminal)
  exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff e).2
    (ordinalGroupoidSingular_rlp_monomorphisms h)

-- The walking coherent isomorphism satisfies the Segal and completeness conditions.
example :
    IsSegalSpace (coherentNerve.obj coherentIso.{0}) ∧
      SSet.modelCategoryQuillen.I.rlp
        (horizontalRestriction (coherentNerve.obj coherentIso.{0}) coherentIso.sourceInclusion.{0}) := by
  let h : categoricalFibrations (terminal.from coherentIso.{0}) :=
    antitone_rlp inf_le_left _ coherentIso.rlp_terminal_from
  exact ⟨coherentNerve_isSegalSpace_of_categoricalFibrant _ h,
    SSet.rlp_monomorphisms ▸ coherentNerve_coherentSourceRestriction_rlp_monomorphisms _ h⟩

end LeanFormalizations.CompleteSegalSpaces
