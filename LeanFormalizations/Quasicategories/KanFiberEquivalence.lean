module

public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import LeanFormalizations.Quasicategories.PullbackRelativeDeformation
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
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Homotopy equivalences on strict fibers of Kan fibrations

For diagrams over the same Kan base, a homotopy equivalence between
the total spaces of Kan fibrations gives homotopy equivalences on the
actual pullbacks over Kan test objects. This supplies the Kan
base-change step for HTT Proposition 3.3.1.5 and Corollary 4.2.1.7.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet KanHomotopyCategory

noncomputable section

private theorem fibration_pullback_fst {A B S : SSet.{u}} (f : A ⟶ S) (p : B ⟶ S)
    [Fibration p] : Fibration (pullback.fst f p) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback f p).flip
      ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance))

private theorem fibration_pullback_snd {A B S : SSet.{u}} (p : A ⟶ S) [Fibration p]
    (f : B ⟶ S) : Fibration (pullback.snd p f) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback p f)
      ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance))

private def directMap {A B S T : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S}
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S) :
    pullback p t ⟶ pullback q t :=
  pullback.lift (pullback.fst p t ≫ f) (pullback.snd p t)
    (by rw [Category.assoc, h, pullback.condition])

private def changeBase {A S T U : SSet.{u}} (p : A ⟶ S) {t : T ⟶ S} {u' : U ⟶ S}
    (i : T ⟶ U) (h : i ≫ u' = t) : pullback p t ⟶ pullback p u' :=
  pullback.lift (pullback.fst p t) (pullback.snd p t ≫ i)
    (by rw [Category.assoc, h, pullback.condition])

private theorem directMap_isPullback {A B S T : SSet.{u}} {p : A ⟶ S} {q : B ⟶ S}
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S) :
    IsPullback (pullback.fst p t) (directMap f h t) f (pullback.fst q t) := by
  have w : pullback.fst p t ≫ f = directMap f h t ≫ pullback.fst q t :=
    (pullback.lift_fst _ _ _).symm
  apply IsPullback.of_isLimit' ⟨w⟩
  refine PullbackCone.IsLimit.mk w (fun c ↦ pullback.lift c.fst (c.snd ≫ pullback.snd q t) ?_)
    (fun _ ↦ pullback.lift_fst _ _ _) ?_ ?_
  · rw [← h, ← Category.assoc, c.condition, Category.assoc, pullback.condition, Category.assoc]
  · intro c
    apply pullback.hom_ext
    · simp only [directMap, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, c.condition]
    · simp only [directMap, Category.assoc, pullback.lift_snd]
  · intro c m hm hn
    apply pullback.hom_ext
    · rw [hm, pullback.lift_fst]
    · rw [pullback.lift_snd, ← hn, Category.assoc]
      rw [show directMap f h t ≫ pullback.snd q t = pullback.snd p t from pullback.lift_snd _ _ _]

private theorem changeBase_isPullback {A S T U : SSet.{u}} (p : A ⟶ S)
    {t : T ⟶ S} {u' : U ⟶ S} (i : T ⟶ U) (h : i ≫ u' = t) :
    IsPullback (pullback.snd p t) (changeBase p i h) i (pullback.snd p u') := by
  have w : pullback.snd p t ≫ i = changeBase p i h ≫ pullback.snd p u' :=
    (pullback.lift_snd _ _ _).symm
  apply IsPullback.of_isLimit' ⟨w⟩
  refine PullbackCone.IsLimit.mk w (fun c ↦ pullback.lift (c.snd ≫ pullback.fst p u') c.fst ?_)
    (fun _ ↦ pullback.lift_snd _ _ _) ?_ ?_
  · rw [Category.assoc, pullback.condition, ← Category.assoc, ← c.condition, Category.assoc, h]
  · intro c
    apply pullback.hom_ext
    · simp only [changeBase, Category.assoc, pullback.lift_fst]
    · simp only [changeBase, Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd, c.condition]
  · intro c m hm hn
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← hn, Category.assoc]
      rw [show changeBase p i h ≫ pullback.fst p u' = pullback.fst p t from pullback.lift_fst _ _ _]
    · rw [hm, pullback.lift_snd]

private theorem classOf_isIso_simplicial {X Y : KanHomotopyCategory.{u}}
    (i : X.obj ⟶ Y.obj) [IsIso i] : IsIso (classOf (X := X) (Y := Y) i) := by
  refine ⟨⟨classOf (inv i), ?_, ?_⟩⟩
  · rw [← classOf_comp, IsIso.hom_inv_id, classOf_id]
  · rw [← classOf_comp, IsIso.inv_hom_id, classOf_id]

private theorem changeBase_equivalence_of_anodyne {A S T U : SSet.{u}}
    [T.KanComplex] [U.KanComplex] (p : A ⟶ S) [Fibration p]
    {t : T ⟶ S} {u' : U ⟶ S} (i : T ⟶ U) (h : i ≫ u' = t)
    (hi : anodyneExtensions i) :
    HasSimplicialHomotopyInverse (changeBase p i h) := by
  let : Mono i := by
    change (monomorphisms SSet.{u}) i
    rw [← boundary_rlp_llp_eq_monomorphisms, ← SSet.rlp_monomorphisms]
    exact antitone_llp (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms) _ hi
  let v := pullback.snd p u'
  let : Fibration v := fibration_pullback_snd p u'
  obtain ⟨r, hr, H, h₀, h₁, hside⟩ := exists_relativeDeformationRetraction_of_anodyne i hi
  obtain ⟨s, K, hs, _, hk₀, hk₁, _, _⟩ :=
    exists_pullback_relativeDeformationRetraction i v r hr H h₀ h₁ hside
  let : Fibration (pullback.snd p t) := fibration_pullback_snd p t
  let : (pullback p t).KanComplex := isFibrant_of_fibration (pullback.snd p t)
  let : (pullback p u').KanComplex := isFibrant_of_fibration v
  let : Fibration (pullback.fst i v) := fibration_pullback_fst i v
  let : (pullback i v).KanComplex := isFibrant_of_fibration (pullback.fst i v)
  let A₀ : KanHomotopyCategory.{u} := ⟨pullback p t, inferInstance⟩
  let B₀ : KanHomotopyCategory.{u} := ⟨pullback p u', inferInstance⟩
  let C₀ : KanHomotopyCategory.{u} := ⟨pullback i v, inferInstance⟩
  have hv : HasSimplicialHomotopyInverse (pullback.snd i v) := by
    refine ⟨s, ⟨?_⟩, ⟨?_⟩⟩
    · rw [hs]
      exact SSet.RelativeMorphism.Homotopy.refl _
    · refine ⟨K, hk₀, hk₁, ?_⟩
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨u, _⟩
      exact u.property.elim
  let e := (changeBase_isPullback p i h).isoPullback
  let : IsIso (classOf (X := A₀) (Y := C₀) e.hom) := classOf_isIso_simplicial (X := A₀) (Y := C₀) e.hom
  let : IsIso (classOf (X := C₀) (Y := B₀) (pullback.snd i v)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hv
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A₀) (Y := B₀) _).1
  have hc := congrArg (classOf (X := A₀) (Y := B₀))
    (changeBase_isPullback p i h).isoPullback_hom_snd.symm
  rw [hc, classOf_comp (X := A₀) (Y := C₀) (Z := B₀)]
  infer_instance

private theorem directMap_equivalence_of_fibration_test
    {A B S T : SSet.{u}} [A.KanComplex] [B.KanComplex] [T.KanComplex]
    {p : A ⟶ S} [Fibration p] {q : B ⟶ S} [Fibration q]
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S) [Fibration t]
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (directMap f h t) := by
  let : Fibration (pullback.fst q t) := fibration_pullback_fst q t
  let : Fibration (pullback.snd p t) := fibration_pullback_snd p t
  let : Fibration (pullback.snd q t) := fibration_pullback_snd q t
  let : (pullback p t).KanComplex := isFibrant_of_fibration (pullback.snd p t)
  let : (pullback q t).KanComplex := isFibrant_of_fibration (pullback.snd q t)
  let B₀ : KanHomotopyCategory.{u} := ⟨pullback q t, inferInstance⟩
  let A₀ : KanHomotopyCategory.{u} := ⟨pullback p t, inferInstance⟩
  have h' := hasSimplicialHomotopyInverse_pullback_snd_of_fibration f (pullback.fst q t) hf
  let : Fibration (pullback.fst f (pullback.fst q t)) := fibration_pullback_fst f _
  let : (pullback f (pullback.fst q t)).KanComplex :=
    isFibrant_of_fibration (pullback.fst f (pullback.fst q t))
  let C₀ : KanHomotopyCategory.{u} := ⟨pullback f (pullback.fst q t), inferInstance⟩
  let e := (directMap_isPullback f h t).isoPullback
  let : IsIso (classOf (X := A₀) (Y := C₀) e.hom) := classOf_isIso_simplicial (X := A₀) (Y := C₀) e.hom
  let : IsIso (classOf (X := C₀) (Y := B₀) (pullback.snd f (pullback.fst q t))) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h'
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A₀) (Y := B₀) _).1
  have hc := congrArg (classOf (X := A₀) (Y := B₀))
    (directMap_isPullback f h t).isoPullback_hom_snd.symm
  rw [hc, classOf_comp (X := A₀) (Y := C₀) (Z := B₀)]
  infer_instance

private theorem directMap_equivalence
    {A B S T : SSet.{u}} [A.KanComplex] [B.KanComplex] [S.KanComplex] [T.KanComplex]
    {p : A ⟶ S} [Fibration p] {q : B ⟶ S} [Fibration q]
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S)
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (directMap f h t) := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let d := factorizationData J.rlp.llp J.rlp t
  let : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  let : d.Z.KanComplex := isFibrant_of_fibration d.p
  let a := changeBase p d.i d.fac
  let b := changeBase q d.i d.fac
  let f' := directMap f h d.p
  let : Fibration (pullback.snd p t) := fibration_pullback_snd p t
  let : Fibration (pullback.snd q t) := fibration_pullback_snd q t
  let : Fibration (pullback.snd p d.p) := fibration_pullback_snd p d.p
  let : Fibration (pullback.snd q d.p) := fibration_pullback_snd q d.p
  let AP : KanHomotopyCategory.{u} := ⟨pullback p t, isFibrant_of_fibration (pullback.snd p t)⟩
  let BP : KanHomotopyCategory.{u} := ⟨pullback q t, isFibrant_of_fibration (pullback.snd q t)⟩
  let AQ : KanHomotopyCategory.{u} := ⟨pullback p d.p, isFibrant_of_fibration (pullback.snd p d.p)⟩
  let BQ : KanHomotopyCategory.{u} := ⟨pullback q d.p, isFibrant_of_fibration (pullback.snd q d.p)⟩
  let : IsIso (classOf (X := AP) (Y := AQ) a) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 <| changeBase_equivalence_of_anodyne p d.i d.fac d.hi
  let : IsIso (classOf (X := BP) (Y := BQ) b) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 <| changeBase_equivalence_of_anodyne q d.i d.fac d.hi
  let : IsIso (classOf (X := AQ) (Y := BQ) f') :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 <| directMap_equivalence_of_fibration_test f h d.p hf
  have w : directMap f h t ≫ b = a ≫ f' := by
    apply pullback.hom_ext
    · simp only [b, a, f', directMap, changeBase, Category.assoc,
        pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [b, a, f', directMap, changeBase, Category.assoc,
        pullback.lift_snd_assoc, pullback.lift_snd]
  have : IsIso (classOf (X := AP) (Y := BP) (directMap f h t) ≫ classOf (Y := BQ) b) := by
    have hw := congrArg (classOf (X := AP) (Y := BQ)) w
    rw [classOf_comp (X := AP) (Y := BP) (Z := BQ),
      classOf_comp (X := AP) (Y := AQ) (Z := BQ)] at hw
    rw [hw]
    infer_instance
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := AP) (Y := BP) _).1
    (IsIso.of_isIso_comp_right _ (classOf (Y := BQ) b))


/-- A homotopy equivalence over a common Kan base induces a homotopy equivalence
on the actual pullbacks of two Kan fibrations along a Kan test object. -/
theorem hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations
    {A B S T : SSet.{u}} [A.KanComplex] [B.KanComplex] [S.KanComplex] [T.KanComplex]
    {p : A ⟶ S} [Fibration p] {q : B ⟶ S} [Fibration q]
    (f : A ⟶ B) (h : f ≫ q = p) (t : T ⟶ S)
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse
      (pullback.lift (f := q) (g := t) (pullback.fst p t ≫ f) (pullback.snd p t)
        (by rw [Category.assoc, h, pullback.condition])) :=
  directMap_equivalence f h t hf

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

private theorem strictFiber_kanComplex {A S : SSet.{u}} {p : A ⟶ S}
    (hp : leftFibrations p) (t : (Δ[0] : SSet.{u}) ⟶ S) :
    (pullback p t).KanComplex := by
  have h := leftFibrations.of_isPullback (IsPullback.of_hasPullback p t) hp
  let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  apply (leftFibrations_terminal_iff_kanComplex _).1
  rw [show terminal.from (pullback p t) = pullback.snd p t ≫ e.hom from terminal.hom_ext _ _]
  exact leftFibrations.comp_mem _ _ h (MorphismProperty.of_isIso _ _)

private theorem core_fiber_comparison_homotopyEquivalence {A B S : SSet.{u}} [S.Quasicategory]
    {p : A ⟶ S} {q : B ⟶ S} (hp : leftFibrations p) (hq : leftFibrations q)
    (f : A ⟶ B) (h : f ≫ q = p) (t : (Δ[0] : SSet.{u}) ⟶ S)
    (hf : categoricalEquivalences f) :
    HasSimplicialHomotopyInverse (directMap f h t) := by
  let : InnerFibration p := ⟨leftFibrations_le_innerFibrations _ hp⟩
  let : InnerFibration q := ⟨leftFibrations_le_innerFibrations _ hq⟩
  let : A.Quasicategory := SSet.quasicategory_of_innerFibration p
  let : B.Quasicategory := SSet.quasicategory_of_innerFibration q
  let T := (Δ[0] : SSet.{u})
  let : T.KanComplex := kanComplex_standardPoint
  let : T.Quasicategory := inferInstance
  let : (equivalenceCore A : SSet.{u}).KanComplex := kanComplex_equivalenceCore A
  let : (equivalenceCore B : SSet.{u}).KanComplex := kanComplex_equivalenceCore B
  let : (equivalenceCore S : SSet.{u}).KanComplex := kanComplex_equivalenceCore S
  let : (equivalenceCore T : SSet.{u}).KanComplex := kanComplex_equivalenceCore T
  let : (pullback p t).KanComplex := strictFiber_kanComplex hp t
  let : (pullback q t).KanComplex := strictFiber_kanComplex hq t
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
  let α := directMap f h t
  let αc := directMap fc fc_eq tc
  have hc : HasSimplicialHomotopyInverse αc :=
    directMap_equivalence fc fc_eq tc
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
  let : Fibration (pullback.snd pc tc) := fibration_pullback_snd pc tc
  let : Fibration (pullback.snd qc tc) := fibration_pullback_snd qc tc
  let AC : KanHomotopyCategory.{u} := ⟨pullback pc tc, isFibrant_of_fibration (pullback.snd pc tc)⟩
  let BC : KanHomotopyCategory.{u} := ⟨pullback qc tc, isFibrant_of_fibration (pullback.snd qc tc)⟩
  let : IsIso (classOf (X := AP) (Y := AC) eA.hom) :=
    classOf_isIso_simplicial (X := AP) (Y := AC) eA.hom
  let : IsIso (classOf (X := BP) (Y := BC) eB.hom) :=
    classOf_isIso_simplicial (X := BP) (Y := BC) eB.hom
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
  let B₀ : KanHomotopyCategory.{u} :=
    ⟨pullback (fixedSourceArrowsTarget x) (SSet.const y),
      strictFiber_kanComplex (leftFibrations_fixedSourceArrowsTarget x) (SSet.const y)⟩
  let C₀ : KanHomotopyCategory.{u} := ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩
  let : IsIso (classOf (X := A₀) (Y := B₀) i) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hi
  let : IsIso (classOf (X := B₀) (Y := C₀) e.hom) :=
    classOf_isIso_simplicial (X := B₀) (Y := C₀) e.hom
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A₀) (Y := C₀) _).1
  have he := congrArg (classOf (X := A₀) (Y := C₀))
    (pointUndercategoryToFixedSourceArrowsFiber_comp_iso x y).symm
  rw [he, classOf_comp (X := A₀) (Y := B₀) (Z := C₀)]
  infer_instance

end

end LeanFormalizations.Quasicategories
