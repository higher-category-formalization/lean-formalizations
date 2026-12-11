module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveSegal
public import LeanFormalizations.InfinityCosmos.LeibnizIsofibrations

import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveKanLevels
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Reedy fibrancy and completeness for the coherent nerve

The coherent nerve of every quasicategory satisfies the Reedy, Segal and
Rezk completeness conditions of Riehl–Verity E.2.1. Each matching map is
the singularization of a boundary Leibniz cotensor, which is an isofibration.
The same argument for relative matching maps shows that the coherent nerve
sends isofibrations between quasicategories to Reedy fibrations and simplicial
trivial fibrations to trivial Reedy fibrations. Zero-row recovery reflects
the latter lifting property back to simplicial sets.
For completeness, the lifting adjunction transposes the coherent-source
test to lifting against monomorphisms. Singularization preserves that lift.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private theorem quasicategory_terminal : (⊤_ SSet.{u}).Quasicategory := by
  let : IsIso (terminal.from (⊤_ SSet.{u})) :=
    isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  exact (quasicategory_iff_innerFibration _).2
    ((innerFibration_iff _).2 (innerFibrations.of_isIso _))

/-- The ordinal-groupoid coherent nerve of any quasicategory is Reedy fibrant. -/
theorem coherentNerve_isReedyFibrant_of_quasicategory (A : SSet.{u}) [Quasicategory A] :
    IsReedyFibrant (coherentNerve.obj A) := by
  let : (⊤_ SSet.{u}).Quasicategory := quasicategory_terminal
  apply (coherentNerve_isReedyFibrant_iff A).2
  intro n
  let restriction := (pre (boundary.{u} n).ι).app A
  have hRestriction : quasicategoryIsofibrations restriction :=
    Quasicategories.quasicategoryIsofibrations_leibnizCotensor (quasicategoryIsofibrations_terminal_from A)
      (Functor.PullbackObjObj.ofIsTerminal internalHom (boundary.{u} n).ι
        (terminal.from A) terminalIsTerminal)
  exact ordinalGroupoidSingular_fibration_of_quasicategoryIsofibrations restriction hRestriction

/-- The coherent nerve sends an isofibration with quasicategory target to a Reedy
fibration, as defined by the relative matching maps in Riehl–Verity C.5.5. -/
theorem coherentNerve_isReedyFibration_of_quasicategoryIsofibrations
    {A B : SSet.{u}} [Quasicategory B] {p : A ⟶ B} (hp : quasicategoryIsofibrations p) :
    IsReedyFibration (coherentNerve.map p) := by
  intro n
  let cotensor := Functor.PullbackObjObj.ofHasPullback internalHom (boundary n).ι p
  let : InnerFibration p := ((quasicategoryIsofibrations_iff p).1 hp).1
  let : InnerFibration cotensor.snd :=
    ⟨innerFibrations.of_isPullback cotensor.isPullback
      (mem_innerFibrations ((ihom (∂Δ[n] : SSet.{u})).map p))⟩
  let : Quasicategory ((internalHom.obj (Opposite.op (Δ[n] : SSet.{u}))).obj B) := by
    change Quasicategory ((ihom Δ[n]).obj B)
    infer_instance
  let : Quasicategory cotensor.pt := quasicategory_of_innerFibration cotensor.snd
  have hCotensor := Quasicategories.quasicategoryIsofibrations_leibnizCotensor hp cotensor
  have hSingular := ordinalGroupoidSingular_fibration_of_quasicategoryIsofibrations cotensor.π hCotensor
  exact (fibration_iff _).2 (((fibrations SSet).arrow_mk_iso_iff
    (coherentNerveRelativeMatchingArrowIso p n)).2 ((fibration_iff _).1 hSingular))

/-- A simplicial trivial fibration induces a trivial Reedy fibration of
coherent nerves, using the relative matching criterion of Riehl–Verity C.5.5. -/
theorem coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms
    {A B : SSet.{u}} {p : A ⟶ B} (hp : (monomorphisms SSet).rlp p) :
    IsReedyTrivialFibration (coherentNerve.map p) := by
  intro n
  let cotensor := Functor.PullbackObjObj.ofHasPullback internalHom (boundary n).ι p
  exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff (coherentNerveRelativeMatchingArrowIso p n)).2
    (ordinalGroupoidSingular_rlp_monomorphisms (rlp_monomorphisms_leibnizCotensor hp cotensor))

/-- A coherent nerve map is a trivial Reedy fibration precisely when the
original simplicial map lifts against every monomorphism. -/
theorem coherentNerve_isReedyTrivialFibration_iff_rlp_monomorphisms
    {A B : SSet.{u}} (p : A ⟶ B) :
    IsReedyTrivialFibration (coherentNerve.map p) ↔ (monomorphisms SSet).rlp p := by
  constructor
  · intro hp
    let e : Arrow.mk (rowZero.map (coherentNerve.map p)) ≅ Arrow.mk p :=
      Arrow.isoMk (coherentNerveCompRowZeroIso.app A) (coherentNerveCompRowZeroIso.app B)
        (coherentNerveCompRowZeroIso.hom.naturality p).symm
    exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff e).1
      (rowZero_rlp_monomorphisms_of_isReedyTrivialFibration hp)
  · exact coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms

/-- The ordinal-groupoid coherent nerve of any quasicategory satisfies the inner-horn Segal condition. -/
theorem coherentNerve_isSegalSpace_of_quasicategory (A : SSet.{u}) [Quasicategory A] :
    IsSegalSpace (coherentNerve.obj A) :=
  (coherentNerve_isSegalSpace_iff_isReedyFibrant A).2 (coherentNerve_isReedyFibrant_of_quasicategory A)

private theorem rlp_monomorphisms_pre_coherentSource (A : SSet.{u}) [Quasicategory A] :
    (monomorphisms SSet).rlp ((pre coherentIso.sourceInclusion.{u}).app A) := by
  let : (⊤_ SSet.{u}).Quasicategory := quasicategory_terminal
  let p := terminal.from A
  let s := coherentIso.sourceInclusion.{u}
  let sourceCotensor := Functor.PullbackObjObj.ofIsTerminal internalHom s p terminalIsTerminal
  intro X Y j hj
  let : Mono j := hj
  let product := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) s j
  change HasLiftingProperty j sourceCotensor.π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff product sourceCotensor]
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk product.ι ≅ Arrow.mk product.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let cotensor := Functor.PullbackObjObj.ofHasPullback internalHom j p
  have hIso : quasicategoryIsofibrations cotensor.π :=
    Quasicategories.quasicategoryIsofibrations_leibnizCotensor
      (quasicategoryIsofibrations_terminal_from A) cotensor
  exact (internalHomAdjunction₂.hasLiftingProperty_iff product.flipTensor cotensor).2
    ((quasicategoryIsofibrations_iff _).1 hIso).2

/-- Rezk completeness of the coherent nerve of any quasicategory, expressed as
vertical trivial fibration lifting for its actual coherent-source restriction. -/
theorem coherentNerve_coherentSourceRestriction_rlp_monomorphisms_of_quasicategory
    (A : SSet.{u}) [Quasicategory A] :
    (monomorphisms SSet).rlp
      (horizontalRestriction (coherentNerve.obj A) coherentIso.sourceInclusion.{u}) := by
  let e : Arrow.mk (horizontalRestriction (coherentNerve.obj A) coherentIso.sourceInclusion.{u}) ≅
      Arrow.mk (ordinalGroupoidSingular.map ((pre coherentIso.sourceInclusion.{u}).app A)) :=
    Arrow.isoMk (coherentNerveWeightedLimitIso coherentIso A)
      (coherentNerveWeightedLimitIso Δ[0] A)
      (coherentNerveWeightedLimitIso_natural_weight coherentIso.sourceInclusion.{u} A).symm
  exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff e).2
    (ordinalGroupoidSingular_rlp_monomorphisms (rlp_monomorphisms_pre_coherentSource A))

/-- The coherent nerve of a quasicategory satisfies the geometric complete Segal-space conditions. -/
theorem coherentNerve_completeSegal_conditions_of_quasicategory (A : SSet.{u}) [Quasicategory A] :
    IsSegalSpace (coherentNerve.obj A) ∧ SSet.modelCategoryQuillen.I.rlp
      (horizontalRestriction (coherentNerve.obj A) coherentIso.sourceInclusion.{u}) :=
  ⟨coherentNerve_isSegalSpace_of_quasicategory A,
    SSet.rlp_monomorphisms ▸ coherentNerve_coherentSourceRestriction_rlp_monomorphisms_of_quasicategory A⟩

-- The directed walking arrow has a Kan degree-one matching map.
example : Fibration (matchingMap (coherentNerve.obj (nerve (Fin 2))) 1) :=
  coherentNerve_isReedyFibrant_of_quasicategory _ 1

-- The coherent-source restriction of the directed walking arrow lifts against a vertical boundary.
example : HasLiftingProperty (boundary.{0} 1).ι
    (horizontalRestriction (coherentNerve.obj (nerve (Fin 2))) coherentIso.sourceInclusion.{0}) :=
  (coherentNerve_completeSegal_conditions_of_quasicategory _).2 _
    (SSet.modelCategoryQuillen.boundary_ι_mem_I 1)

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

-- Relative matching in horizontal degree one over the walking arrow.
example :
    let B := nerve (Fin 2)
    let p : coherentIso.{0} ⨯ B ⟶ B := Limits.prod.snd
    Fibration (relativeMatchingMap (coherentNerve.map p) 1) := by
  dsimp only
  have hp : quasicategoryIsofibrations (Limits.prod.snd : coherentIso.{0} ⨯ nerve (Fin 2) ⟶ _) :=
    quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      (quasicategoryIsofibrations_terminal_from coherentIso)
  exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hp 1

-- In degree one the trivial lifting result applies over the inner horn of the 2-simplex.
example :
    let B : SSet.{0} := horn 2 (1 : Fin 3)
    let p : coherentIso.{0} ⨯ B ⟶ B := Limits.prod.snd
    (monomorphisms SSet).rlp (relativeMatchingMap (coherentNerve.map p) 1) := by
  dsimp only
  have hp : (monomorphisms SSet).rlp (Limits.prod.snd : coherentIso.{0} ⨯ (horn 2 (1 : Fin 3) : SSet) ⟶ _) :=
    (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) coherentIso.rlp_terminal_from
  exact coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms hp 1

-- Lift a horizontal 1-simplex boundary in the zero row of a coherent nerve map.
example :
    let B := (Δ[1] : SSet.{0})
    let p : coherentIso.{0} ⨯ B ⟶ B := Limits.prod.snd
    HasLiftingProperty (boundary 1).ι (rowZero.map (coherentNerve.map p)) := by
  dsimp only
  have hp : (monomorphisms SSet).rlp (Limits.prod.snd : coherentIso.{0} ⨯ Δ[1] ⟶ _) :=
    (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) coherentIso.rlp_terminal_from
  exact rowZero_rlp_monomorphisms_of_isReedyTrivialFibration
    (coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms hp) _ inferInstance

-- Reflection recovers an actual horizontal boundary lift over a two-point base.
example :
    let B : SSet.{0} := ∂Δ[1]
    let p : coherentIso.{0} ⨯ B ⟶ B := Limits.prod.snd
    HasLiftingProperty (boundary 1).ι p := by
  intro B p
  have hp : (monomorphisms SSet).rlp p :=
    (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      coherentIso.rlp_terminal_from
  have hN := coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms hp
  exact (coherentNerve_isReedyTrivialFibration_iff_rlp_monomorphisms p).1 hN _ inferInstance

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
