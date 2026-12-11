module

public import LeanFormalizations.Quasicategories.KanFiberEquivalence
public import LeanFormalizations.Quasicategories.LoopCospanConeFibers
public import LeanFormalizations.Quasicategories.SuspensionCoconeFibers
public import LeanFormalizations.Quasicategories.ZeroEdges
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Based loop spaces of the represented mapping spaces

The pullback of a Kan fibration with contractible total space along itself
models the strict based loop space of its base. The suspension and loop
mapping-space calculations use this over the specified zero edge.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped CategoryTheory.Prod Opposite Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet KanHomotopyCategory

noncomputable section

private theorem sourceEndpoint_eq_pre (X : SSet.{u}) :
    arrowEndpoint X 0 =
      (MonoidalClosed.pre (SSet.stdSimplex.δ (1 : Fin 2))).app X ≫ pointCotensorNatIso.hom.app X := by
  let d := SSet.stdSimplex.δ.{u} (1 : Fin 2)
  let P : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj X
  let s (T : SSet.{u}) : T ⟶ (Δ[0] : SSet.{u}) ⊗ T :=
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 T)
  have hs {T U : SSet.{u}} (f : T ⟶ U) : s T ≫ Δ[0] ◁ f = f ≫ s U := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [s]
  have hδ : s P ≫ d ▷ P = leftCylinderEndpoint 0 P := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [s, leftCylinderEndpoint, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst]
      congr 1
    · simp [s, leftCylinderEndpoint]
  rw [pointCotensorNatIso_hom_app]
  change arrowEndpoint X 0 = (MonoidalClosed.pre d).app X ≫ s _ ≫ (ihom.ev Δ[0]).app X
  rw [← reassoc_of% (hs ((MonoidalClosed.pre d).app X))]
  change arrowEndpoint X 0 = s P ≫ MonoidalClosed.uncurry ((MonoidalClosed.pre d).app X)
  have h : MonoidalClosed.uncurry ((MonoidalClosed.pre d).app X) = (d ▷ P) ≫ (ihom.ev Δ[1]).app X := by
    exact MonoidalClosed.uncurry_pre d X
  rw [h, ← Category.assoc, hδ, arrowEndpoint]

private theorem rlp_monomorphisms_sourceEndpoint (X : SSet.{u}) [X.KanComplex] :
    (monomorphisms SSet.{u}).rlp (arrowEndpoint X 0) := by
  let d := SSet.stdSimplex.δ.{u} (1 : Fin 2)
  have hd : anodyneExtensions d :=
    leftAnodyneExtensions_le_anodyneExtensions d leftAnodyneExtensions_initialEndpoint
  let s := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom d
    (terminal.from X) terminalIsTerminal
  have liftPre : (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre d).app X) := by
    intro A B j hj
    let : Mono j := hj
    let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) d j
    change HasLiftingProperty j s.π
    rw [← internalHomAdjunction₂.hasLiftingProperty_iff pp s]
    exact anodyneExtensions_pushoutObjObjι' pp hd _
      ((fibration_iff _).1 (inferInstance : Fibration (terminal.from X)))
  rw [sourceEndpoint_eq_pre]
  exact (monomorphisms _).rlp.comp_mem _ _ liftPre (rlp_of_isIso _ _)

/-- Fixed-source paths in a Kan complex lift every monomorphism over the terminal object. -/
theorem rlp_monomorphisms_fixedSourceArrows_terminal {X : SSet.{u}} [X.KanComplex]
    (b : X _⦋0⦌) : (monomorphisms SSet.{u}).rlp (terminal.from (fixedSourceArrows b)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.const b
  let q : fixedSourceArrows b ⟶ (Δ[0] : SSet.{u}) := pullback.snd (arrowEndpoint X 0) v
  have hq : (monomorphisms SSet.{u}).rlp q :=
    (monomorphisms _).rlp.of_isPullback (IsPullback.of_hasPullback (arrowEndpoint X 0) v)
      (rlp_monomorphisms_sourceEndpoint X)
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [show terminal.from (fixedSourceArrows b) = q ≫ terminal.from Δ[0] from terminal.hom_ext _ _]
  exact (monomorphisms _).rlp.comp_mem _ _ hq (rlp_of_isIso _ _)


/-- The first projection of the pullback of a Kan fibration is a Kan fibration. -/
theorem kanFibration_pullback_fst {A B S : SSet.{u}} (f : A ⟶ S) (p : B ⟶ S)
    [Fibration p] : Fibration (pullback.fst f p) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.of_isPullback
    (IsPullback.of_hasPullback f p).flip ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance))

/-- The second projection of the pullback of a Kan fibration is a Kan fibration. -/
theorem kanFibration_pullback_snd {A B S : SSet.{u}} (p : A ⟶ S) [Fibration p]
    (f : B ⟶ S) : Fibration (pullback.snd p f) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.rlp.of_isPullback
    (IsPullback.of_hasPullback p f) ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance))

private def isoOfHomotopyInverse {A B : KanHomotopyCategory.{u}}
    (f : A.obj ⟶ B.obj) (h : HasSimplicialHomotopyInverse f) : A ≅ B := by
  let := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B) f).2 h
  exact asIso (classOf f)

private def isoOfSimplicialIso {A B : KanHomotopyCategory.{u}}
    (e : A.obj ≅ B.obj) : A ≅ B where
  hom := classOf e.hom
  inv := classOf e.inv
  hom_inv_id := by rw [← classOf_comp, e.hom_inv_id, classOf_id]
  inv_hom_id := by rw [← classOf_comp, e.inv_hom_id, classOf_id]

private theorem kanComplex_terminal : (⊤_ SSet.{u}).KanComplex := by
  apply (isFibrant_iff _).2
  rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _]
  infer_instance

/-- A map between Kan complexes with homotopy-invertible terminal maps is a homotopy equivalence. -/
theorem homotopyInverse_of_terminal_comparison {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (ha : HasSimplicialHomotopyInverse (terminal.from A))
    (hb : HasSimplicialHomotopyInverse (terminal.from B)) :
    HasSimplicialHomotopyInverse f := by
  let A₀ : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let B₀ : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let C₀ : KanHomotopyCategory.{u} := ⟨⊤_ SSet.{u}, kanComplex_terminal⟩
  let u := classOf (X := A₀) (Y := B₀) f
  let v := classOf (X := B₀) (Y := C₀) (terminal.from B)
  let : IsIso v := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hb
  have : IsIso (u ≫ v) := by
    rw [← classOf_comp, show f ≫ terminal.from B = terminal.from A from terminal.hom_ext _ _]
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 ha
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 (IsIso.of_isIso_comp_right u v)

/-- A chosen vertex of a contractible Kan complex gives a homotopy equivalence from the point. -/
theorem homotopyInverse_of_terminal_point {A : SSet.{u}} [A.KanComplex]
    (a : A _⦋0⦌) (h : HasSimplicialHomotopyInverse (terminal.from A)) :
    HasSimplicialHomotopyInverse (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  let D : KanHomotopyCategory.{u} := ⟨Δ[0], inferInstance⟩
  let T : KanHomotopyCategory.{u} := ⟨⊤_ SSet.{u}, kanComplex_terminal⟩
  apply homotopyInverse_of_terminal_comparison _ _ h
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := D) (Y := T) _).1
  change IsIso (isoOfSimplicialIso (A := D) (B := T) e).hom
  infer_instance

private theorem exists_map_to_fixedSourceArrows {A B : SSet.{u}} (f : A ⟶ B)
    (a : A _⦋0⦌) (h : (monomorphisms SSet.{u}).rlp (terminal.from A)) :
    ∃ k : A ⟶ fixedSourceArrows (f.app (op ⦋0⦌) a),
      k ≫ fixedSourceArrowsTarget (f.app (op ⦋0⦌) a) = f := by
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms h
    (show (SSet.const a : A ⟶ A) ≫ terminal.from A = terminal.from A from terminal.hom_ext _ _)
    (Category.id_comp (terminal.from A))
  let K := homotopyOfCoherentCylinder H h₀ h₁
  let L := (β_ A (Δ[1] : SSet.{u})).inv ≫ K.h ≫ f
  have l₀ : leftCylinderEndpoint 0 A ≫ L = SSet.const (f.app (op ⦋0⦌) a) := by
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, show L = _ from rfl, Category.assoc,
      Iso.hom_inv_id_assoc, reassoc_of% (SSet.Homotopy.h₀ K), SSet.const_comp]
  have l₁ : leftCylinderEndpoint 1 A ≫ L = f := by
    rw [← ι₁_braiding_eq_leftCylinderEndpoint, show L = _ from rfl, Category.assoc,
      Iso.hom_inv_id_assoc, reassoc_of% (SSet.Homotopy.h₁ K)]
  let k := (fixedSourceArrowsHomEquiv (f.app (op ⦋0⦌) a)).symm ⟨L, l₀⟩
  refine ⟨k, ?_⟩
  rw [← fixedSourceArrowsHomEquiv_target, Equiv.apply_symm_apply]
  exact l₁

/-- Free endpoint evaluation on fixed-source paths in a Kan complex is a Kan fibration. -/
theorem pullback_fibration_of_fixedSourceTarget {X : SSet.{u}} [X.KanComplex]
    (x : X _⦋0⦌) : Fibration (fixedSourceArrowsTarget x) :=
  fibration_of_leftFibrations_of_kanComplex _ (leftFibrations_fixedSourceArrowsTarget x)

private theorem repeated_fibration_basedLoopIso {E M N : SSet.{u}} [M.KanComplex] [N.KanComplex]
    (p : E ⟶ M) [Fibration p] (f : M ⟶ N) (hf : HasSimplicialHomotopyInverse f)
    (a : E _⦋0⦌) (hE : (monomorphisms SSet.{u}).rlp (terminal.from E)) :
    Nonempty (⟨pullback p p, by
      let : E.KanComplex := isFibrant_of_fibration p
      let := kanFibration_pullback_fst p p
      exact isFibrant_of_fibration (pullback.fst p p)⟩ ≅
      (⟨cylinderMappingFiber ((p ≫ f).app (op ⦋0⦌) a) ((p ≫ f).app (op ⦋0⦌) a),
        cylinderMappingFiber_kanComplex _ _⟩ : KanHomotopyCategory.{u})) := by
  let : E.KanComplex := isFibrant_of_fibration p
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : Fibration (pullback.fst p p) := kanFibration_pullback_fst p p
  let j : (Δ[0] : SSet.{u}) ⟶ E := SSet.const a
  let b := (p ≫ f).app (op ⦋0⦌) a
  let q := fixedSourceArrowsTarget b
  let R := pullback f q
  let r : R ⟶ M := pullback.fst f q
  let Rb := pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ N)
  let : Fibration q := pullback_fibration_of_fixedSourceTarget b
  let : Fibration r := kanFibration_pullback_fst f q
  let : Fibration (pullback.snd p (j ≫ p)) := kanFibration_pullback_snd p (j ≫ p)
  let : Fibration (pullback.fst j (pullback.fst p p)) := kanFibration_pullback_fst j _
  let : Fibration (pullback.snd r (j ≫ p)) := kanFibration_pullback_snd r (j ≫ p)
  let : Fibration (pullback.snd q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ N)) :=
    kanFibration_pullback_snd q _
  let : R.KanComplex := isFibrant_of_fibration r
  let : (fixedSourceArrows b).KanComplex := isFibrant_of_fibration q
  obtain ⟨k, hk⟩ := exists_map_to_fixedSourceArrows (p ≫ f) a hE
  let m : E ⟶ R := pullback.lift p k hk.symm
  have hm : m ≫ r = p := pullback.lift_fst _ _ _
  have hTermE : HasSimplicialHomotopyInverse (terminal.from E) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hE
  have hTermQ : HasSimplicialHomotopyInverse (terminal.from (fixedSourceArrows b)) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_monomorphisms_fixedSourceArrows_terminal b)
  have hR : HasSimplicialHomotopyInverse (pullback.snd f q) :=
    hasSimplicialHomotopyInverse_pullback_snd_of_fibration f q hf
  let R₀ : KanHomotopyCategory.{u} := ⟨R, inferInstance⟩
  let Q₀ : KanHomotopyCategory.{u} := ⟨fixedSourceArrows b, inferInstance⟩
  let T₀ : KanHomotopyCategory.{u} := ⟨⊤_ SSet.{u}, kanComplex_terminal⟩
  have hTermR : HasSimplicialHomotopyInverse (terminal.from R) := by
    rw [show terminal.from R = pullback.snd f q ≫ terminal.from (fixedSourceArrows b)
      from terminal.hom_ext _ _]
    apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := R₀) (Y := T₀) _).1
    rw [classOf_comp (Y := Q₀)]
    let : IsIso (classOf (X := R₀) (Y := Q₀) (pullback.snd f q)) :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hR
    let : IsIso (classOf (X := Q₀) (Y := T₀) (terminal.from (fixedSourceArrows b))) :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hTermQ
    infer_instance
  have hM := homotopyInverse_of_terminal_comparison m hTermE hTermR
  have hJ := homotopyInverse_of_terminal_point a hTermE
  let P₀ : KanHomotopyCategory.{u} := ⟨pullback p p, isFibrant_of_fibration (pullback.fst p p)⟩
  let J₀ : KanHomotopyCategory.{u} := ⟨pullback j (pullback.fst p p),
    isFibrant_of_fibration (pullback.fst j (pullback.fst p p))⟩
  let E₀ : KanHomotopyCategory.{u} := ⟨pullback p (j ≫ p),
    isFibrant_of_fibration (pullback.snd p (j ≫ p))⟩
  let K₀ : KanHomotopyCategory.{u} := ⟨pullback r (j ≫ p),
    isFibrant_of_fibration (pullback.snd r (j ≫ p))⟩
  let L₀ : KanHomotopyCategory.{u} := ⟨Rb, isFibrant_of_fibration (pullback.snd q (SSet.const b))⟩
  let C₀ : KanHomotopyCategory.{u} := ⟨cylinderMappingFiber b b, cylinderMappingFiber_kanComplex b b⟩
  have hc : (j ≫ p) ≫ f = SSet.const b := by
    rw [Category.assoc, SSet.const_comp]
  exact ⟨(isoOfHomotopyInverse (A := J₀) (B := P₀) _
      (hasSimplicialHomotopyInverse_pullback_snd_of_fibration j (pullback.fst p p) hJ)).symm ≪≫
    isoOfSimplicialIso (A := J₀) (B := E₀)
      (pullbackRightPullbackFstIso p p j ≪≫ pullbackSymmetry _ _) ≪≫
    isoOfHomotopyInverse (A := E₀) (B := K₀) _
      (hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations m hm (j ≫ p) hM) ≪≫
    isoOfSimplicialIso (A := K₀) (B := L₀)
      (pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso f q (j ≫ p) ≪≫
        pullback.congrHom hc rfl ≪≫ pullbackSymmetry _ _) ≪≫
    isoOfSimplicialIso (A := L₀) (B := C₀) (fixedSourceTargetFiberIso b b)⟩


private theorem homotopyInverse_of_categoricalEquivalences_between_Kan
    {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] {f : A ⟶ B}
    (h : categoricalEquivalences f) : HasSimplicialHomotopyInverse f := by
  obtain ⟨g, hA, hB⟩ := (categoricalEquivalences_iff_exists_inverse f).1 h
  obtain ⟨HA, hA₀, hA₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq hA
  obtain ⟨HB, hB₀, hB₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq hB
  exact ⟨g, ⟨homotopyOfCoherentCylinder HA hA₀ hA₁⟩,
    ⟨homotopyOfCoherentCylinder HB hB₀ hB₁⟩⟩

private theorem loopCospan_based_iso {X M : SSet.{u}} [X.Quasicategory] [M.KanComplex]
    {x y z : X _⦋0⦌} (e : SSet.Edge z y) (hz : IsFinal X z)
    {c : (leftJoinExtensions (loopCospan e.edge)) _⦋0⦌}
    (hc : IsLimitCone (loopCospan e.edge) c)
    (f : rightMappingSpace x y ⟶ M) (hf : HasSimplicialHomotopyInverse f)
    (a : (rightMappingSpaceOverEdge x e) _⦋0⦌) :
    let b := (rightMappingSpaceOverEdgeToTarget x e ≫ f).app (op ⦋0⦌) a
    Nonempty ((⟨rightMappingSpace x (limitConeApex (loopCospan e.edge) c),
      rightMappingSpace_kanComplex _ _⟩ : KanHomotopyCategory.{u}) ≅
      (⟨cylinderMappingFiber b b, cylinderMappingFiber_kanComplex _ _⟩ : KanHomotopyCategory.{u})) := by
  obtain ⟨s, _, he, hP, hK, hp, hE⟩ := exists_loopConeRepresentableKanPullback x e hz hc
  let p := rightMappingSpaceOverEdgeToTarget x e
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : Fibration p := hp
  let : (rightMappingSpace x (limitConeApex (loopCospan e.edge) c)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (loopCospanConeFiber x e).KanComplex := hK
  let : (rightMappingSpaceOverEdge x e).KanComplex := isFibrant_of_fibration p
  let : Fibration (pullback.fst p p) := kanFibration_pullback_fst p p
  obtain ⟨I⟩ := repeated_fibration_basedLoopIso p f hf a hE
  let V₀ : KanHomotopyCategory.{u} := ⟨rightMappingSpace x (limitConeApex (loopCospan e.edge) c), inferInstance⟩
  let C₀ : KanHomotopyCategory.{u} := ⟨loopCospanConeFiber x e, hK⟩
  let P₀ : KanHomotopyCategory.{u} := ⟨pullback p p, isFibrant_of_fibration (pullback.fst p p)⟩
  exact ⟨isoOfHomotopyInverse (A := V₀) (B := C₀)
    (s ≫ limitConeRestrictionAtVertex (loopCospan e.edge) c x)
    (homotopyInverse_of_categoricalEquivalences_between_Kan he) ≪≫
      isoOfSimplicialIso (A := C₀) (B := P₀) hP.isoPullback ≪≫ I⟩

private theorem suspensionSpan_based_iso {X M : SSet.{u}} [X.Quasicategory] [M.KanComplex]
    {x y z : X _⦋0⦌} (e : SSet.Edge x z) (hz : IsInitial X z)
    {c : (joinExtensions (suspensionSpan e.edge)) _⦋0⦌}
    (hc : IsColimitCocone (suspensionSpan e.edge) c)
    (f : leftMappingSpace x y ⟶ M) (hf : HasSimplicialHomotopyInverse f)
    (a : (leftMappingSpaceOverEdge e y) _⦋0⦌) :
    let b := (leftMappingSpaceOverEdgeToSource e y ≫ f).app (op ⦋0⦌) a
    Nonempty ((⟨leftMappingSpace (colimitCoconeApex (suspensionSpan e.edge) c) y,
      leftMappingSpace_kanComplex _ _⟩ : KanHomotopyCategory.{u}) ≅
      (⟨cylinderMappingFiber b b, cylinderMappingFiber_kanComplex _ _⟩ : KanHomotopyCategory.{u})) := by
  obtain ⟨s, _, he, hP, hK, hp, hE⟩ := exists_suspensionCoconeRepresentableKanPullback e hz hc y
  let p := leftMappingSpaceOverEdgeToSource e y
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  let : Fibration p := hp
  let : (leftMappingSpace (colimitCoconeApex (suspensionSpan e.edge) c) y).KanComplex :=
    leftMappingSpace_kanComplex _ _
  let : (suspensionSpanCoconeFiber e y).KanComplex := hK
  let : (leftMappingSpaceOverEdge e y).KanComplex := isFibrant_of_fibration p
  let : Fibration (pullback.fst p p) := kanFibration_pullback_fst p p
  obtain ⟨I⟩ := repeated_fibration_basedLoopIso p f hf a hE
  let V₀ : KanHomotopyCategory.{u} := ⟨leftMappingSpace (colimitCoconeApex (suspensionSpan e.edge) c) y, inferInstance⟩
  let C₀ : KanHomotopyCategory.{u} := ⟨suspensionSpanCoconeFiber e y, hK⟩
  let P₀ : KanHomotopyCategory.{u} := ⟨pullback p p, isFibrant_of_fibration (pullback.fst p p)⟩
  exact ⟨isoOfHomotopyInverse (A := V₀) (B := C₀)
    (s ≫ colimitCoconeRestrictionAtVertex (suspensionSpan e.edge) c y)
    (homotopyInverse_of_categoricalEquivalences_between_Kan he) ≪≫
      isoOfSimplicialIso (A := C₀) (B := P₀) hP.isoPullback ≪≫ I⟩


private theorem exists_homotopyInverse_of_iso {A B : KanHomotopyCategory.{u}} (i : A ≅ B) :
    ∃ f : A.obj ⟶ B.obj, HasSimplicialHomotopyInverse f := by
  obtain ⟨f, hf⟩ := Quot.mk_surjective i.hom
  refine ⟨f, (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B) _).1 ?_⟩
  change classOf (X := A) (Y := B) f = i.hom at hf
  rw [hf]
  infer_instance

/-- The actual mapping spaces out of a supplied suspension and into a supplied
loop object have simplicial homotopy equivalences to the based loops of the same
strict cylinder mapping space. The basepoint is the specific edge of the given
zero factorization. This is the objectwise comparison in HA Remark 1.1.2.8 and
Cnossen Definition 4.1.6 and Lemma 4.1.7. -/
theorem exists_suspension_loop_basedMappingSpaceEquivalences
    {X : SSet.{u}} [X.Quasicategory] {x z y : X _⦋0⦌}
    (hz : IsZero X z) (e : ZeroEdgeFactorization x z y)
    {cSusp : (joinExtensions (suspensionSpan e.toZero.edge)) _⦋0⦌}
    {cLoop : (leftJoinExtensions (loopCospan e.fromZero.edge)) _⦋0⦌}
    (hSusp : IsColimitCocone (suspensionSpan e.toZero.edge) cSusp)
    (hLoop : IsLimitCone (loopCospan e.fromZero.edge) cLoop) :
    ∃ (b : (cylinderMappingFiber x y) _⦋0⦌)
      (s : leftMappingSpace (colimitCoconeApex (suspensionSpan e.toZero.edge) cSusp) y ⟶
        cylinderMappingFiber b b)
      (l : rightMappingSpace x (limitConeApex (loopCospan e.fromZero.edge) cLoop) ⟶
        cylinderMappingFiber b b),
      (cylinderMappingFiberHomEquiv x y (SSet.yonedaEquiv.symm b)).val =
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm e.edge.edge ∧
      HasSimplicialHomotopyInverse s ∧ HasSimplicialHomotopyInverse l := by
  obtain ⟨aSusp, qSusp⟩ := exists_leftMappingSpaceOverEdge_vertex_of_triangle e.triangle
  obtain ⟨aLoop, qLoop⟩ := exists_rightMappingSpaceOverEdge_vertex_of_triangle e.triangle
  let u := (leftMappingSpaceOverEdgeToSource e.toZero y).app (op ⦋0⦌) aSusp
  let v := (rightMappingSpaceOverEdgeToTarget x e.fromZero).app (op ⦋0⦌) aLoop
  let f := leftMappingSpaceToCylinderFiber x y
  let g := rightMappingSpaceToCylinderFiber x y
  let b := f.app (op ⦋0⦌) u
  have hr : (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y (SSet.yonedaEquiv.symm v)).val =
      (simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge.edge := by
    rw [rightMappingSpaceHomEquiv_vertex_val]
    exact congrArg (fun a : SSet.Edge x y ↦ (simplicialJoinStdIso.{u} 0 0).hom ≫
      SSet.yonedaEquiv.symm a.edge) qLoop
  have hl : (leftMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y (SSet.yonedaEquiv.symm u)).val =
      (simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge.edge := qSusp
  have wh : b = g.app (op ⦋0⦌) v :=
    left_right_cylinderComparison_vertex_eq x y u v (hl.trans hr.symm)
  have hbase : (cylinderMappingFiberHomEquiv x y (SSet.yonedaEquiv.symm b)).val =
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm e.edge.edge := by
    change (cylinderMappingFiberHomEquiv x y (SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) u))).val = _
    rw [← SSet.yonedaEquiv_symm_comp, leftMappingSpaceToCylinderFiber_computation,
      hl, ← Category.assoc, cylinderToPrefixPointJoin_zero_comp_std]
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  obtain ⟨I⟩ := suspensionSpan_based_iso e.toZero hz.1 hSusp f
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y) aSusp
  obtain ⟨J⟩ := loopCospan_based_iso e.fromZero hz.2 hLoop g
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y) aLoop
  obtain ⟨s, hs⟩ := exists_homotopyInverse_of_iso I
  have hLoopMaps : ∃ l : rightMappingSpace x (limitConeApex (loopCospan e.fromZero.edge) cLoop) ⟶
      cylinderMappingFiber (g.app (op ⦋0⦌) v) (g.app (op ⦋0⦌) v), HasSimplicialHomotopyInverse l :=
    exists_homotopyInverse_of_iso J
  rw [← wh] at hLoopMaps
  obtain ⟨l, hloop⟩ := hLoopMaps
  exact ⟨b, s, l, hbase, hs, hloop⟩

end
end LeanFormalizations.Quasicategories
