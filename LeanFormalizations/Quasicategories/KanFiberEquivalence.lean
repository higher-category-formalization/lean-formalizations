module

public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Homotopy equivalences on strict fibers of Kan fibrations

For diagrams over the same Kan base, a homotopy equivalence between
the total spaces of Kan fibrations gives homotopy equivalences on the
actual pullbacks over Kan test objects. Over a quasicategory, a categorical
equivalence between left fibrations likewise gives a homotopy equivalence
on each pullback along a map from a Kan complex. The case of a vertex gives
the fiber comparison used in HTT Corollary 4.2.1.7.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet KanHomotopyCategory

noncomputable section

private theorem isofibration_of_leftFibration {A S : SSet.{u}} {p : A ⟶ S}
    (hp : leftFibrations p) : quasicategoryIsofibrations p :=
  (quasicategoryIsofibrations_iff _).2
    ⟨⟨leftFibrations_le_innerFibrations _ hp⟩,
      leftAnodyneExtensions_coherentSource p hp⟩

private def coreIsoOfKan (A : SSet.{u}) [A.KanComplex] :
    (equivalenceCore A : SSet.{u}) ≅ A where
  hom := (equivalenceCore A).ι
  inv := (equivalenceCoreLiftEquiv A A).symm (𝟙 A)
  inv_hom_id := (equivalenceCoreLiftEquiv A A).apply_symm_apply _
  hom_inv_id := by
    apply (cancel_mono (equivalenceCore A).ι).1
    rw [Category.assoc, show (equivalenceCoreLiftEquiv A A).symm (𝟙 A) ≫ (equivalenceCore A).ι = 𝟙 A
      from (equivalenceCoreLiftEquiv A A).apply_symm_apply _, Category.comp_id, Category.id_comp]

/-- A categorical equivalence over a quasicategory between left fibrations induces a
simplicial homotopy equivalence on the strict pullbacks along any Kan test complex. -/
theorem hasSimplicialHomotopyInverse_pullbackMap_of_leftFibrations
    {A B S T : SSet.{u}} [S.Quasicategory] [T.KanComplex]
    {p : A ⟶ S} {q : B ⟶ S} (hp : leftFibrations p) (hq : leftFibrations q)
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S) (hf : categoricalEquivalences f) :
    HasSimplicialHomotopyInverse (kanPullbackMapOver f h t) := by
  let : InnerFibration p := ⟨leftFibrations_le_innerFibrations _ hp⟩
  let : InnerFibration q := ⟨leftFibrations_le_innerFibrations _ hq⟩
  let : A.Quasicategory := SSet.quasicategory_of_innerFibration p
  let : B.Quasicategory := SSet.quasicategory_of_innerFibration q
  let : T.Quasicategory := inferInstance
  let : (equivalenceCore A : SSet.{u}).KanComplex := kanComplex_equivalenceCore A
  let : (equivalenceCore B : SSet.{u}).KanComplex := kanComplex_equivalenceCore B
  let : (equivalenceCore S : SSet.{u}).KanComplex := kanComplex_equivalenceCore S
  let : (equivalenceCore T : SSet.{u}).KanComplex := kanComplex_equivalenceCore T
  let : (pullback p t).KanComplex := kanComplex_pullback_of_leftFibrations p hp t
  let : (pullback q t).KanComplex := kanComplex_pullback_of_leftFibrations q hq t
  let pc := equivalenceCoreMap p
  let qc := equivalenceCoreMap q
  let tc := equivalenceCoreMap t
  let fc := equivalenceCoreMap f
  let : Fibration pc := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p
    (isofibration_of_leftFibration hp)
  let : Fibration qc := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations q
    (isofibration_of_leftFibration hq)
  have fc_eq : fc ≫ qc = pc := by
    change equivalenceCoreFunctor.map f ≫ equivalenceCoreFunctor.map q = _
    rw [← Functor.map_comp, h]
    rfl
  let α := kanPullbackMapOver f h t
  let αc := kanPullbackMapOver fc fc_eq tc
  have hc : HasSimplicialHomotopyInverse αc :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations fc fc_eq tc
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hf)
  let hpull := (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (IsPullback.of_hasPullback p t).flip (isofibration_of_leftFibration hp)).flip
  let hqll := (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (IsPullback.of_hasPullback q t).flip (isofibration_of_leftFibration hq)).flip
  let eA := (coreIsoOfKan (pullback p t)).symm ≪≫ hpull.isoPullback
  let eB := (coreIsoOfKan (pullback q t)).symm ≪≫ hqll.isoPullback
  have eA₁ : eA.hom ≫ pullback.fst pc tc ≫ (equivalenceCore A).ι = pullback.fst p t := by
    change ((coreIsoOfKan (pullback p t)).inv ≫ hpull.isoPullback.hom) ≫
        pullback.fst pc tc ≫ (equivalenceCore A).ι = _
    rw [Category.assoc, hpull.isoPullback_hom_fst_assoc, equivalenceCoreMap_ι,
      ← Category.assoc]
    exact (coreIsoOfKan (pullback p t)).inv_hom_id_assoc _
  have eA₂ : eA.hom ≫ pullback.snd pc tc ≫ (equivalenceCore T).ι = pullback.snd p t := by
    change ((coreIsoOfKan (pullback p t)).inv ≫ hpull.isoPullback.hom) ≫
        pullback.snd pc tc ≫ (equivalenceCore T).ι = _
    rw [Category.assoc, hpull.isoPullback_hom_snd_assoc, equivalenceCoreMap_ι,
      ← Category.assoc]
    exact (coreIsoOfKan (pullback p t)).inv_hom_id_assoc _
  have eB₁ : eB.hom ≫ pullback.fst qc tc ≫ (equivalenceCore B).ι = pullback.fst q t := by
    change ((coreIsoOfKan (pullback q t)).inv ≫ hqll.isoPullback.hom) ≫
        pullback.fst qc tc ≫ (equivalenceCore B).ι = _
    rw [Category.assoc, hqll.isoPullback_hom_fst_assoc, equivalenceCoreMap_ι,
      ← Category.assoc]
    exact (coreIsoOfKan (pullback q t)).inv_hom_id_assoc _
  have eB₂ : eB.hom ≫ pullback.snd qc tc ≫ (equivalenceCore T).ι = pullback.snd q t := by
    change ((coreIsoOfKan (pullback q t)).inv ≫ hqll.isoPullback.hom) ≫
        pullback.snd qc tc ≫ (equivalenceCore T).ι = _
    rw [Category.assoc, hqll.isoPullback_hom_snd_assoc, equivalenceCoreMap_ι,
      ← Category.assoc]
    exact (coreIsoOfKan (pullback q t)).inv_hom_id_assoc _
  have w : α ≫ eB.hom = eA.hom ≫ αc := by
    apply pullback.hom_ext
    · apply (cancel_mono (equivalenceCore B).ι).1
      have ha : α ≫ pullback.fst q t = pullback.fst p t ≫ f := pullback.lift_fst _ _ _
      have hb : αc ≫ pullback.fst qc tc = pullback.fst pc tc ≫ fc := pullback.lift_fst _ _ _
      change α ≫ eB.hom ≫ pullback.fst qc tc ≫ (equivalenceCore B).ι =
        eA.hom ≫ αc ≫ pullback.fst qc tc ≫ (equivalenceCore B).ι
      rw [eB₁, ha, reassoc_of% hb,
        show fc ≫ (equivalenceCore B).ι = (equivalenceCore A).ι ≫ f from equivalenceCoreMap_ι f,
        reassoc_of% eA₁]
    · apply (cancel_mono (equivalenceCore T).ι).1
      have ha : α ≫ pullback.snd q t = pullback.snd p t := pullback.lift_snd _ _ _
      have hb : αc ≫ pullback.snd qc tc = pullback.snd pc tc := pullback.lift_snd _ _ _
      change α ≫ eB.hom ≫ pullback.snd qc tc ≫ (equivalenceCore T).ι =
        eA.hom ≫ αc ≫ pullback.snd qc tc ≫ (equivalenceCore T).ι
      rw [eB₂, ha, reassoc_of% hb, eA₂]
  let AP : KanHomotopyCategory.{u} := ⟨pullback p t, inferInstance⟩
  let BP : KanHomotopyCategory.{u} := ⟨pullback q t, inferInstance⟩
  let : Fibration (pullback.snd pc tc) := kanFibration_pullback_snd pc tc
  let : Fibration (pullback.snd qc tc) := kanFibration_pullback_snd qc tc
  let AC : KanHomotopyCategory.{u} := ⟨pullback pc tc, isFibrant_of_fibration (pullback.snd pc tc)⟩
  let BC : KanHomotopyCategory.{u} := ⟨pullback qc tc, isFibrant_of_fibration (pullback.snd qc tc)⟩
  let : IsIso (classOf (X := AP) (Y := AC) eA.hom) :=
    isIso_kanHomotopyClass_of_isIso (X := AP) (Y := AC) eA.hom
  let : IsIso (classOf (X := BP) (Y := BC) eB.hom) :=
    isIso_kanHomotopyClass_of_isIso (X := BP) (Y := BC) eB.hom
  let : IsIso (classOf (X := AC) (Y := BC) αc) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hc
  have : IsIso (classOf (X := AP) (Y := BP) α ≫ classOf (Y := BC) eB.hom) := by
    have hw := congrArg (classOf (X := AP) (Y := BC)) w
    rw [classOf_comp (X := AP) (Y := BP) (Z := BC),
      classOf_comp (X := AP) (Y := AC) (Z := BC)] at hw
    rw [hw]
    infer_instance
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := AP) (Y := BP) _).1
    (IsIso.of_isIso_comp_right _ (classOf (Y := BC) eB.hom))

/-- A categorical equivalence between left fibrations over a quasicategory induces a
simplicial homotopy equivalence on the strict fibers over each vertex. This is the
fiber comparison used in HTT Corollary 4.2.1.7. -/
theorem core_fiber_comparison_homotopyEquivalence {A B S : SSet.{u}} [S.Quasicategory]
    {p : A ⟶ S} {q : B ⟶ S} (hp : leftFibrations p) (hq : leftFibrations q)
    (f : A ⟶ B) (h : f ≫ q = p) (t : (Δ[0] : SSet.{u}) ⟶ S)
    (hf : categoricalEquivalences f) :
    HasSimplicialHomotopyInverse (kanPullbackMapOver f h t) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact hasSimplicialHomotopyInverse_pullbackMap_of_leftFibrations hp hq f h t hf

/-- The actual prefix comparison from the left mapping space to the strict
cylinder fiber is a simplicial homotopy equivalence. This is the left comparison
in HTT Corollary 4.2.1.8. -/
theorem hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber
    {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (leftMappingSpaceToCylinderFiber x y) := by
  let i := pointUndercategoryToFixedSourceArrowsFiber x y
  let e := fixedSourceTargetFiberIso x y
  have hi : HasSimplicialHomotopyInverse i :=
    core_fiber_comparison_homotopyEquivalence
      (leftFibrations_joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (leftFibrations_fixedSourceArrowsTarget x)
      (pointUndercategoryToFixedSourceArrows x)
      (pointUndercategoryToFixedSourceArrows_target x) (SSet.const y)
      (categoricalEquivalences_pointUndercategoryToFixedSourceArrows x)
  let A₀ : KanHomotopyCategory.{u} := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let B₀ : KanHomotopyCategory.{u} :=
    ⟨pullback (fixedSourceArrowsTarget x) (SSet.const y),
      kanComplex_pullback_of_leftFibrations _ (leftFibrations_fixedSourceArrowsTarget x)
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)⟩
  let C₀ : KanHomotopyCategory.{u} := ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩
  let : IsIso (classOf (X := A₀) (Y := B₀) i) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hi
  let : IsIso (classOf (X := B₀) (Y := C₀) e.hom) :=
    isIso_kanHomotopyClass_of_isIso (X := B₀) (Y := C₀) e.hom
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A₀) (Y := C₀) _).1
  have he := congrArg (classOf (X := A₀) (Y := C₀))
    (pointUndercategoryToFixedSourceArrowsFiber_comp_iso x y).symm
  rw [he, classOf_comp (X := A₀) (Y := B₀) (Z := C₀)]
  infer_instance

end

end LeanFormalizations.Quasicategories
