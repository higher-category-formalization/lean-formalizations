module

import LeanFormalizations.Quasicategories.OrdinaryExtensionRetracts
import LeanFormalizations.Quasicategories.MixedGeneratingAttachments
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty EnrichedCategory MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.StrictBatchComparisonTests

open RightMappingComparison EnrichedColimitObjects FixedFunctionMappingSpace SimplicialWalkingArrow SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev T := 𝟙_ SSet.{0}
private abbrev J := coherentIso.{0}
private abbrev C := unitHoms Unit
private abbrev E := (⊥_ SSet.{0})
private abbrev W₀ := asSCat E
private abbrev W₁ := asSCat T
private abbrev r : E ⟶ T := initial.to _
private abbrev g := walkingSimplicialArrow.map r

-- A one-object Kan enrichment with coherent-isomorphism endomorphisms and
-- Boolean conjunction as composition (the identity is the vertex true).
private abbrev mul := coherentIso.sourceContraction.{0}
private abbrev vb (z : J _⦋0⦌) := WalkingIso.equivBool (z.obj 0)

private theorem mul_vertex (x y : J _⦋0⦌) : vb (mul.app (op ⦋0⦌) (x, y)) = (vb x && vb y) := by
  change WalkingIso.equivBool (coherentIso.homEquivVertices _ mul (x, y)) = _
  change WalkingIso.equivBool ((coherentIso.homEquivVertices (J ⊗ J))
    ((coherentIso.homEquivVertices (J ⊗ J)).symm (fun s ↦ if vb s.2 then s.1.obj 0 else WalkingIso.zero)) (x, y)) = _
  rw [Equiv.apply_symm_apply]
  change WalkingIso.equivBool (if vb y then x.obj 0 else WalkingIso.zero) = _
  cases vb y
  · simp only [Bool.false_eq_true, ite_false, Bool.and_false]
    rfl
  · simp

private def C' : SCat.{0} := @EnrichedCat.of SSet.{0} _ _ Unit
  { Hom := fun _ _ ↦ J
    id := fun _ ↦ SSet.const coherentIso.x₁
    comp := fun _ _ _ ↦ mul
    id_comp := by
      intro _ _
      apply (coherentIso.homEquivVertices _).injective
      funext z
      apply WalkingIso.equivBool.injective
      change vb (mul.app (op ⦋0⦌) (coherentIso.x₁, z)) = vb z
      rw [mul_vertex]
      rfl
    comp_id := by
      intro _ _
      apply (coherentIso.homEquivVertices _).injective
      funext z
      apply WalkingIso.equivBool.injective
      change vb (mul.app (op ⦋0⦌) (z, coherentIso.x₁)) = vb z
      rw [mul_vertex]
      exact Bool.and_true _
    assoc := by
      intro _ _ _ _
      apply (coherentIso.homEquivVertices _).injective
      funext z
      rcases z with ⟨a, b, d⟩
      apply WalkingIso.equivBool.injective
      change vb (mul.app (op ⦋0⦌) (mul.app (op ⦋0⦌) (a, b), d)) =
        vb (mul.app (op ⦋0⦌) (a, mul.app (op ⦋0⦌) (b, d)))
      simp only [mul_vertex, Bool.and_assoc] }

private abbrev inc : T ⟶ J := SSet.const coherentIso.x₁
private def u : C ⟶ C' where
  obj _ := ()
  map _ _ := inc
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    apply (coherentIso.homEquivVertices _).injective
    funext z
    rcases z with ⟨a, b⟩
    apply WalkingIso.equivBool.injective
    change vb coherentIso.x₁ = vb (mul.app (op ⦋0⦌) (coherentIso.x₁, coherentIso.x₁))
    rw [mul_vertex]
    rfl
private abbrev p : C ⟶ C := 𝟙 C
private abbrev p' : C' ⟶ C := toCodiscrete (fun _ ↦ ())
private theorem targetSquare : CommSq p u (𝟙 C) p' := ⟨codiscrete_hom_ext rfl⟩

private theorem T_kan : T.KanComplex := (isFibrant_iff_of_isTerminal (𝟙 T) isTerminalTensorUnit).2 inferInstance
private theorem J_kan : J.KanComplex := (isFibrant_iff J).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
  (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))
private theorem iso_inv {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] : HasSimplicialHomotopyInverse f :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms f (rlp_of_isIso _ _)
private theorem inc_inv : HasSimplicialHomotopyInverse inc := by
  let _ := T_kan
  let _ := J_kan
  exact homotopyInverse_of_terminal_comparison inc (by
    let e : T ≅ ⊤_ SSet.{0} := isTerminalTensorUnit.uniqueUpToIso terminalIsTerminal
    rw [show terminal.from T = e.hom from terminal.hom_ext _ _]
    exact iso_inv _) (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ coherentIso.rlp_terminal_from)

private theorem localData : RelativeBoundaryDiagram.LocalKanComparison targetSquare where
  sourceKan _ _ := T_kan
  lowerKan _ _ := T_kan
  targetKan _ _ := J_kan
  lowerTargetKan _ _ := T_kan
  sourceFibration _ _ := inferInstanceAs (Fibration (𝟙 T))
  targetFibration _ _ := (isFibrant_iff_of_isTerminal (toUnit J) isTerminalTensorUnit).1 J_kan
  upperInverse _ _ := inc_inv
  lowerInverse x y := by
    let m : T ⟶ T := targetHomMap targetSquare x y
    let _ : IsIso m := isIso_of_isTerminal isTerminalTensorUnit isTerminalTensorUnit m
    exact iso_inv m

section TwoCells

variable (c₁ : Cofan (fun _ : Bool ↦ W₀)) (c₂ : Cofan (fun _ : Bool ↦ W₁))
  (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂)

private def batchM : c₁.pt ⟶ c₂.pt :=
  hc₁.desc (Cofan.mk c₂.pt (fun a ↦ g ≫ c₂.inj a))

-- Attach two cells simultaneously along the identity of the old coproduct.
-- The two supplied coproducts are the only enriched colimits used.
private def batch : AttachCells.{0} (fun _ : Bool ↦ g) (batchM c₁ c₂ hc₁) where
  ι := Bool
  π := id
  cofan₁ := c₁
  cofan₂ := c₂
  isColimit₁ := hc₁
  isColimit₂ := hc₂
  m := batchM c₁ c₂ hc₁
  hm a := hc₁.fac _ (.mk a)
  g₁ := 𝟙 _
  g₂ := 𝟙 _
  isPushout := IsPushout.of_id_fst

private abbrev boundary :
    RelativeBoundary ((𝟙 c₁.pt) ≫ batchM c₁ c₂ hc₁) p (fun _ ↦ ()) where
  old := toCodiscrete (fun _ ↦ ())
  lower := toCodiscrete (fun _ ↦ ())
  old_obj := rfl
  lower_obj := rfl

private abbrev boundary' := targetBoundary targetSquare (boundary c₁ c₂ hc₁)
private abbrev bdata := batch c₁ c₂ hc₁ hc₂

private def oldTerminal : IsTerminal
    (strictExtensionSpace (shrinkBoundary (batchM c₁ c₂ hc₁) (boundary c₁ c₂ hc₁))) :=
  strictIdentityIsTerminal _ (codiscrete_hom_ext rfl)

private def oldTerminal' : IsTerminal
    (strictExtensionSpace (shrinkBoundary (batchM c₁ c₂ hc₁) (boundary' c₁ c₂ hc₁))) :=
  strictIdentityIsTerminal _ (codiscrete_hom_ext rfl)

private def newCoef (a : Bool) : J ⟶ (ihom T).obj J :=
  if a then curry (SSet.const coherentIso.x₁ : T ⊗ J ⟶ J) else curry (snd T J)

private abbrev labels : (bdata c₁ c₂ hc₁ hc₂).cofan₂.pt → C' := fun _ ↦ ()

private def newFamily : J ⟶ space (labels c₁ c₂ hc₁ hc₂) :=
  Fan.IsLimit.lift (walkingNewFanIsLimit (bdata c₁ c₂ hc₁ hc₂) (labels c₁ c₂ hc₁ hc₂))
    (fun a ↦ newCoef a)

private def emptyPowerTerminal (H : SSet.{0}) : IsTerminal ((ihom E).obj H) :=
  IsTerminal.ofUniqueHom
    (fun P ↦ curry ((IsInitial.isInitialObj (tensorRight P) E initialIsInitial).to H))
    (fun P f ↦ by
      apply uncurry_injective
      exact (IsInitial.isInitialObj (tensorRight P) E initialIsInitial).hom_ext _ _)

private theorem newFamily_compatible :
    newFamily c₁ c₂ hc₁ hc₂ ≫ enrichedComparison (bdata c₁ c₂ hc₁ hc₂).m p' (labels c₁ c₂ hc₁ hc₂) =
      (oldTerminal' c₁ c₂ hc₁).from J ≫
        enrichedMatchingData (bdata c₁ c₂ hc₁ hc₂).isPushout.flip (boundary' c₁ c₂ hc₁) := by
  apply Fan.IsLimit.hom_ext (walkingMatchingFanIsLimit (bdata c₁ c₂ hc₁ hc₂) (labels c₁ c₂ hc₁ hc₂) p')
  intro a
  apply pullback.hom_ext
  · exact (emptyPowerTerminal J).hom_ext _ _
  · exact (IsTerminal.isTerminalObj (ihom T) _ isTerminalTensorUnit).hom_ext _ _

private def strictFamily : J ⟶ strictExtensionSpace (boundary' c₁ c₂ hc₁) :=
  (enrichedSuccessor_isPullback (bdata c₁ c₂ hc₁ hc₂).isPushout.flip (boundary' c₁ c₂ hc₁)).lift
    (newFamily c₁ c₂ hc₁ hc₂) ((oldTerminal' c₁ c₂ hc₁).from J)
    (newFamily_compatible c₁ c₂ hc₁ hc₂)

-- The actual strict extension has the independently specified forward
-- coefficient on each cell, including the nonconstant false-indexed family.
private theorem strictFamily_cell (a : Bool) :
    strictFamily c₁ c₂ hc₁ hc₂ ≫ newCoordinate (i := (bdata c₁ c₂ hc₁ hc₂).g₂) (boundary' c₁ c₂ hc₁) ≫
      walkingNewProjection (bdata c₁ c₂ hc₁ hc₂) (labels c₁ c₂ hc₁ hc₂) a = newCoef a := by
  rw [← Category.assoc]
  have hh : strictFamily c₁ c₂ hc₁ hc₂ ≫
      newCoordinate (i := (bdata c₁ c₂ hc₁ hc₂).g₂) (boundary' c₁ c₂ hc₁) = newFamily c₁ c₂ hc₁ hc₂ :=
    (enrichedSuccessor_isPullback (bdata c₁ c₂ hc₁ hc₂).isPushout.flip (boundary' c₁ c₂ hc₁)).lift_fst _ _ _
  rw [hh]
  exact Fan.IsLimit.fac (walkingNewFanIsLimit (bdata c₁ c₂ hc₁ hc₂) (labels c₁ c₂ hc₁ hc₂)) _ a

example : HasSimplicialHomotopyInverse
    (strictTargetMap targetSquare (boundary c₁ c₂ hc₁) (boundary' c₁ c₂ hc₁) rfl rfl) := by
  let m := batchM c₁ c₂ hc₁
  let b := boundary c₁ c₂ hc₁
  let b' := boundary' c₁ c₂ hc₁
  let _ : (strictExtensionSpace (shrinkBoundary m b)).KanComplex :=
    (isFibrant_iff_of_isTerminal (𝟙 _) (oldTerminal c₁ c₂ hc₁)).2 inferInstance
  let _ : (strictExtensionSpace (shrinkBoundary m b')).KanComplex :=
    (isFibrant_iff_of_isTerminal (𝟙 _) (oldTerminal' c₁ c₂ hc₁)).2 inferInstance
  let changeOld := stageTargetMap targetSquare m b b' rfl rfl
  let _ : IsIso changeOld := isIso_of_isTerminal (oldTerminal c₁ c₂ hc₁) (oldTerminal' c₁ c₂ hc₁) _
  exact walkingBatchTarget_inverse (bdata c₁ c₂ hc₁ hc₂) b (fun _ ↦ inferInstanceAs (Mono r))
    targetSquare b' rfl rfl localData (iso_inv changeOld)

-- The comparison is homotopy invertible even though the varying target's
-- false-indexed coordinate can take a value outside the image of the source.
private theorem strictFamily_zero_no_preimage : ¬ ∃ z : T ⟶ strictExtensionSpace (boundary c₁ c₂ hc₁),
    z ≫ strictTargetMap targetSquare (boundary c₁ c₂ hc₁) (boundary' c₁ c₂ hc₁) rfl rfl =
      SSet.const coherentIso.x₀ ≫ strictFamily c₁ c₂ hc₁ hc₂ := by
  rintro ⟨z, hz⟩
  let b := boundary c₁ c₂ hc₁
  let b' := boundary' c₁ c₂ hc₁
  let c := bdata c₁ c₂ hc₁ hc₂
  let φ : c.cofan₂.pt → C := fun _ ↦ ()
  let π' := walkingNewProjection c (u.obj ∘ φ) false
  let π := walkingNewProjection c φ false
  let n := newCoordinate (i := c.g₂) b
  let n' := newCoordinate (i := c.g₂) b'
  have h := congrArg (fun t : T ⟶ strictExtensionSpace b' ↦ t ≫ n' ≫ π') hz
  simp only [Category.assoc] at h
  have h₁ : strictTargetMap targetSquare b b' rfl rfl ≫ n' = n ≫ post φ u :=
    newCoordinate_target (i := c.g₂) targetSquare b b' rfl rfl
  have h₂ : post φ u ≫ π' = π ≫ (ihom T).map inc :=
    walkingNewProjection_target c φ (u₀ := u) false
  have h₃ : strictFamily c₁ c₂ hc₁ hc₂ ≫ n' ≫ π' = newCoef false :=
    strictFamily_cell c₁ c₂ hc₁ hc₂ false
  change z ≫ (strictTargetMap targetSquare b b' rfl rfl ≫ n' ≫ π') =
    SSet.const coherentIso.x₀ ≫ (strictFamily c₁ c₂ hc₁ hc₂ ≫ n' ≫ π') at h
  rw [← Category.assoc (strictTargetMap targetSquare b b' rfl rfl), h₁,
    Category.assoc n, h₂, h₃] at h
  have hterm : (z ≫ n ≫ π) = curry (toUnit (T ⊗ T)) :=
    (IsTerminal.isTerminalObj (ihom T) _ isTerminalTensorUnit).hom_ext _ _
  have h' : (z ≫ n ≫ π) ≫ (ihom T).map inc =
      SSet.const coherentIso.x₀ ≫ curry (snd T J) := by
    simp only [Category.assoc]
    exact h
  rw [hterm] at h'
  have e := congrArg uncurry h'
  rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry] at e
  exact Bool.false_ne_true (congrArg (fun m : T ⊗ T ⟶ J ↦ vb (m.app (op ⦋0⦌) (PUnit.unit, PUnit.unit))) e.symm)

-- The same actual simultaneous batch is the sole successor of its original
-- two-stage relative cell complex. No new colimit or one-cell reordering is used.
private def complex : RelativeCellComplex.{0} (fun (_ : Fin 2) (_ : Bool) ↦ g)
    (batchM c₁ c₂ hc₁) where
  toTransfiniteCompositionOfShape :=
    CategoryTheory.TransfiniteCompositionOfShape.ofComposableArrows (ComposableArrows.mk₁ (batchM c₁ c₂ hc₁))
  attachCells j hj := by
    have h : j = 0 := by
      fin_cases j
      · rfl
      · exact (hj (isMax_top : IsMax (⊤ : Fin 2))).elim
    subst j
    exact batch c₁ c₂ hc₁ hc₂

private abbrev complexBoundary : RelativeBoundary (batchM c₁ c₂ hc₁) p (fun _ ↦ ()) where
  old := toCodiscrete (fun _ ↦ ())
  lower := toCodiscrete (fun _ ↦ ())
  old_obj := rfl
  lower_obj := rfl

private theorem complex_comm : (complexBoundary c₁ c₂ hc₁).old ≫ p =
    batchM c₁ c₂ hc₁ ≫ (complexBoundary c₁ c₂ hc₁).lower :=
  codiscrete_hom_ext rfl

example (j : Fin 2) :
    (transfiniteBoundaryDiagram (complex c₁ c₂ hc₁ hc₂).toTransfiniteCompositionOfShape
      (complexBoundary c₁ c₂ hc₁)).StageComparison targetSquare j :=
  relativeCellComplexStageComparison (complex c₁ c₂ hc₁ hc₂) (complexBoundary c₁ c₂ hc₁)
    targetSquare (fun _ _ ↦ inferInstanceAs (Mono r)) (complex_comm c₁ c₂ hc₁) localData j

example : HasSimplicialHomotopyInverse
    (strictTargetMap targetSquare (complexBoundary c₁ c₂ hc₁)
      (targetBoundary targetSquare (complexBoundary c₁ c₂ hc₁)) rfl rfl) :=
  relativeCellComplexComparison (complex c₁ c₂ hc₁ hc₂) (complexBoundary c₁ c₂ hc₁)
    targetSquare (fun _ _ ↦ inferInstanceAs (Mono r)) (complex_comm c₁ c₂ hc₁) localData

-- Evaluate the genuinely varying target family at its zero vertex to obtain
-- a chosen ordinary diagonal in the compared target of the actual complex.
private def chosenOrdinary : OrdinaryExtension (targetBoundary targetSquare (complexBoundary c₁ c₂ hc₁)) := by
  let β := ordinaryOfPoint (boundary' c₁ c₂ hc₁)
    (SSet.const coherentIso.x₀ ≫ strictFamily c₁ c₂ hc₁ hc₂)
  exact ⟨β.lift, β.objects, by
    exact (congrArg (fun q : c₁.pt ⟶ c₂.pt ↦ q ≫ β.lift)
      (Category.id_comp (batchM c₁ c₂ hc₁)).symm).trans β.source, β.target⟩

example : ∃ β : c₂.pt ⟶ C, β.obj = (fun _ ↦ ()) ∧
    batchM c₁ c₂ hc₁ ≫ β = (complexBoundary c₁ c₂ hc₁).old ∧
    β ≫ p = (complexBoundary c₁ c₂ hc₁).lower := by
  obtain ⟨β⟩ := relativeCellComplex_existsOrdinaryExtension (complex c₁ c₂ hc₁ hc₂)
    (complexBoundary c₁ c₂ hc₁) targetSquare (fun _ _ ↦ inferInstanceAs (Mono r))
    (complex_comm c₁ c₂ hc₁) localData (chosenOrdinary c₁ c₂ hc₁ hc₂)
  exact ⟨β.lift, β.objects, β.source, β.target⟩

-- The chosen compared diagonal need not be the strict composite of any
-- original ordinary diagonal with the comparing enriched functor.
example : ¬ ∃ β : OrdinaryExtension (complexBoundary c₁ c₂ hc₁),
    β.lift ≫ u = (chosenOrdinary c₁ c₂ hc₁ hc₂).lift := by
  rintro ⟨β, hβ⟩
  let b := boundary c₁ c₂ hc₁
  let b' := boundary' c₁ c₂ hc₁
  let β₀ : OrdinaryExtension b :=
    ⟨β.lift, β.objects, (congrArg (fun q : c₁.pt ⟶ c₂.pt ↦ q ≫ β.lift)
      (Category.id_comp (batchM c₁ c₂ hc₁))).trans β.source, β.target⟩
  let z := ordinaryPoint β₀
  let t : T ⟶ strictExtensionSpace b' := SSet.const coherentIso.x₀ ≫ strictFamily c₁ c₂ hc₁ hc₂
  let compare := strictTargetMap targetSquare b b' rfl rfl
  have he : (ordinaryOfPoint b' (z ≫ compare)).lift = (ordinaryOfPoint b' t).lift := by
    calc
      _ = (ordinaryOfPoint b z).lift ≫ u := ordinaryOfPoint_targetMap targetSquare b b' rfl rfl z
      _ = β₀.lift ≫ u := congrArg (· ≫ u) (ordinaryOfPoint_ordinaryPoint_lift β₀)
      _ = _ := hβ
  have e := congrArg ordinaryPoint (OrdinaryExtension.ext he)
  rw [ordinaryPoint_ordinaryOfPoint, ordinaryPoint_ordinaryOfPoint] at e
  exact strictFamily_zero_no_preimage c₁ c₂ hc₁ hc₂ ⟨z, e⟩

-- Retract the actual two-cell complex onto its false-indexed walking arrow.
-- The sections are the two original coproduct injections, and the two
-- retractions fold both copies onto the original single walking arrow.
private def foldOld : c₁.pt ⟶ W₀ := hc₁.desc (Cofan.mk W₀ (fun _ ↦ 𝟙 W₀))
private def foldNew : c₂.pt ⟶ W₁ := hc₂.desc (Cofan.mk W₁ (fun _ ↦ 𝟙 W₁))

private theorem foldOld_fac (a : Bool) : c₁.inj a ≫ foldOld c₁ hc₁ = 𝟙 W₀ :=
  hc₁.fac _ (.mk a)
private theorem foldNew_fac (a : Bool) : c₂.inj a ≫ foldNew c₂ hc₂ = 𝟙 W₁ :=
  hc₂.fac _ (.mk a)

-- Neither fold is injective on objects, since each identifies the first
-- objects of two distinct summands of the actual coproduct.
private theorem coproductFold_not_injective (H : SSet.{0})
    (c : Cofan (fun _ : Bool ↦ asSCat H)) (hc : IsColimit c) :
    ¬ Function.Injective (hc.desc (Cofan.mk (asSCat H) (fun _ ↦ 𝟙 _))).obj := by
  let fold := hc.desc (Cofan.mk (asSCat H) (fun _ ↦ 𝟙 _))
  let label := hc.desc (Cofan.mk (unitHoms Bool) (fun a ↦ toCodiscrete (fun _ ↦ a)))
  have hf (a : Bool) : fold.obj ((c.inj a).obj .source) = .source := by
    have e : c.inj a ≫ fold = 𝟙 (asSCat H) := hc.fac _ (.mk a)
    exact congrArg (fun q : asSCat H ⟶ asSCat H ↦ q.obj .source) e
  have hl (a : Bool) : label.obj ((c.inj a).obj .source) = a := by
    have e : c.inj a ≫ label = toCodiscrete (fun _ ↦ a) := hc.fac _ (.mk a)
    exact congrArg (fun q : asSCat H ⟶ unitHoms Bool ↦ q.obj .source) e
  intro hinj
  have he := hinj ((hf false).trans (hf true).symm)
  exact Bool.false_ne_true ((hl false).symm.trans ((congrArg label.obj he).trans (hl true)))

example : ¬ Function.Injective (foldOld c₁ hc₁).obj := coproductFold_not_injective E c₁ hc₁
example : ¬ Function.Injective (foldNew c₂ hc₂).obj := coproductFold_not_injective T c₂ hc₂

private def batchRetract : RetractArrow g (batchM c₁ c₂ hc₁) where
  i := Arrow.homMk (c₁.inj false) (c₂.inj false) ((batch c₁ c₂ hc₁ hc₂).hm false)
  r := Arrow.homMk (foldOld c₁ hc₁) (foldNew c₂ hc₂) (by
    apply Cofan.IsColimit.hom_ext hc₁
    intro a
    change c₁.inj a ≫ foldOld c₁ hc₁ ≫ g = c₁.inj a ≫ batchM c₁ c₂ hc₁ ≫ foldNew c₂ hc₂
    rw [← Category.assoc, foldOld_fac, ← Category.assoc (c₁.inj a)]
    have hm := (batch c₁ c₂ hc₁ hc₂).hm a
    change c₁.inj a ≫ batchM c₁ c₂ hc₁ = g ≫ c₂.inj a at hm
    rw [hm, Category.assoc, foldNew_fac]
    exact (Category.id_comp g).trans (Category.comp_id g).symm)
  retract := by
    apply Arrow.hom_ext
    · exact foldOld_fac c₁ hc₁ false
    · exact foldNew_fac c₂ hc₂ false

private abbrev smallBoundary : RelativeBoundary g p (fun _ ↦ ()) where
  old := toCodiscrete (fun _ ↦ ())
  lower := toCodiscrete (fun _ ↦ ())
  old_obj := rfl
  lower_obj := rfl

private instance : Subsingleton C' := inferInstanceAs (Subsingleton Unit)

private abbrev smallMarked : MarkedEnrichedFunctor (A := W₁) .source .target
    (show C' from ()) (show C' from ()) :=
  (markedFunctorEquiv T (C := C') () ()).symm (SSet.const coherentIso.x₀)

private def smallChosen : OrdinaryExtension (targetBoundary targetSquare smallBoundary) where
  lift := smallMarked.val
  objects := funext (fun _ ↦ Subsingleton.elim _ _)
  source := by
    let lhs : MarkedEnrichedFunctor (A := W₀) .source .target (show C' from ()) (show C' from ()) :=
      ⟨g ≫ smallMarked.val, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    let rhs : MarkedEnrichedFunctor (A := W₀) .source .target (show C' from ()) (show C' from ()) :=
      ⟨(targetBoundary targetSquare smallBoundary).old, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact congrArg Subtype.val ((markedFunctorEquiv E (C := C') () ()).injective (initial.hom_ext
      (markedFunctorEquiv E (C := C') () () lhs) (markedFunctorEquiv E (C := C') () () rhs)))
  target := codiscrete_hom_ext rfl

private theorem homInverted (x y : C) : IsIso (toKanHomotopyCategory.map (u.map x y)) := by
  let _ : (x ⟶[SSet] y).KanComplex := T_kan
  let _ : (u.obj x ⟶[SSet] u.obj y).KanComplex := J_kan
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan (u.map x y)).2 (localData.upperInverse x y)

-- The pulled-back boundary has precisely the two original retraction legs.
example :
    (retractBoundary (batchRetract c₁ c₂ hc₁ hc₂) smallBoundary).old =
      foldOld c₁ hc₁ ≫ smallBoundary.old ∧
    (retractBoundary (batchRetract c₁ c₂ hc₁ hc₂) smallBoundary).lower =
      foldNew c₂ hc₂ ≫ smallBoundary.lower :=
  ⟨rfl, rfl⟩

-- This applies the specialized normalized square theorem, deriving its
-- local Kan comparison data from the two hom fibrations and Kan-homotopy
-- inversion; the actual original diagonal is on the small walking arrow.
example : ∃ β : W₁ ⟶ C, β.obj = (fun _ ↦ ()) ∧
    g ≫ β = smallBoundary.old ∧ β ≫ p = smallBoundary.lower := by
  obtain ⟨β⟩ := relativeCellComplex_retract_existsOrdinaryExtension_of_normalized
    (batchRetract c₁ c₂ hc₁ hc₂) smallBoundary targetSquare (complex c₁ c₂ hc₁ hc₂)
    (fun _ _ ↦ inferInstanceAs (Mono r)) (codiscrete_hom_ext rfl)
    localData.lowerKan localData.sourceFibration localData.targetFibration homInverted smallChosen
  exact ⟨β.lift, β.objects, β.source, β.target⟩

-- A point outside the image of the upper hom comparison is an actual
-- ordinary diagonal in the compared target.
example : ¬ ∃ β : OrdinaryExtension smallBoundary, β.lift ≫ u = smallChosen.lift := by
  rintro ⟨β, hβ⟩
  have hconst : (smallChosen.lift.map .source .target : T ⟶ J) = SSet.const coherentIso.x₀ := by
    have e := (markedFunctorEquiv T (C := C') () ()).apply_symm_apply (SSet.const coherentIso.x₀)
    rw [markedFunctorEquiv_apply, homMap] at e
    change (smallMarked.val.map .source .target : T ⟶ J) ≫ 𝟙 J = _ at e
    exact (Category.comp_id _).symm.trans e
  have he := congrArg (fun q : W₁ ⟶ C' ↦ (show T ⟶ J from q.map .source .target)) hβ
  change (β.lift.map .source .target : T ⟶ T) ≫ inc = _ at he
  rw [hconst] at he
  exact Bool.false_ne_true (congrArg (fun m : T ⟶ J ↦ vb (m.app (op ⦋0⦌) PUnit.unit)) he.symm)

end TwoCells

-- A two-object enrichment with the same nontrivial Kan homs as C'.
private abbrev C₂ := unitHoms Bool
private def C₂' : SCat.{0} := @EnrichedCat.of SSet.{0} _ _ Bool
  { Hom := fun _ _ ↦ J
    id := fun _ ↦ SSet.const coherentIso.x₁
    comp := fun _ _ _ ↦ mul
    id_comp := fun _ _ ↦ e_id_comp SSet (show C' from ()) (show C' from ())
    comp_id := fun _ _ ↦ e_comp_id SSet (show C' from ()) (show C' from ())
    assoc := fun _ _ _ _ ↦ e_assoc SSet (show C' from ()) (show C' from ()) (show C' from ()) (show C' from ()) }

private def u₂ : C₂ ⟶ C₂' where
  obj := id
  map _ _ := inc
  map_id _ := Category.id_comp _
  map_comp _ _ _ := u.map_comp () () ()

private abbrev p₂ : C₂ ⟶ C₂ := 𝟙 C₂
private abbrev p₂' : C₂' ⟶ C₂ := toCodiscrete id
private theorem targetSquare₂ : CommSq p₂ u₂ (𝟙 C₂) p₂' := ⟨codiscrete_hom_ext rfl⟩

private theorem localData₂ : RelativeBoundaryDiagram.LocalKanComparison targetSquare₂ where
  sourceKan _ _ := T_kan
  lowerKan _ _ := T_kan
  targetKan _ _ := J_kan
  lowerTargetKan _ _ := T_kan
  sourceFibration _ _ := inferInstanceAs (Fibration (𝟙 T))
  targetFibration _ _ := (isFibrant_iff_of_isTerminal (toUnit J) isTerminalTensorUnit).1 J_kan
  upperInverse _ _ := inc_inv
  lowerInverse x y := by
    let m : T ⟶ T := targetHomMap targetSquare₂ x y
    let _ := targetHomMap_isIso_of_id targetSquare₂ x y
    exact iso_inv m

section Mixed

private abbrev K := (∂Δ[0] : SSet.{0})
private abbrev O := (Δ[0] : SSet.{0})

private def mixedDom : Bool → SCat.{0}
  | false => asSCat K
  | true => emptyShape

private def mixedCod : Bool → SCat.{0}
  | false => asSCat O
  | true => pointShape

private def mixedMap : ∀ a, mixedDom a ⟶ mixedCod a
  | false => walkingSimplicialArrow.map (∂Δ[0].ι)
  | true => fromEmpty pointShape

private theorem mixedGenerator (a : Bool) : generatingCofibrations (mixedMap a) := by
  cases a
  · exact .boundary 0
  · exact .object

variable (c₁ : Cofan mixedDom) (c₂ : Cofan mixedCod)
  (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂)

private def mixedM : c₁.pt ⟶ c₂.pt :=
  hc₁.desc (Cofan.mk c₂.pt (fun a ↦ mixedMap a ≫ c₂.inj a))

private def mixedBatch : AttachCells.{0} mixedMap (mixedM c₁ c₂ hc₁) where
  ι := Bool
  π := id
  cofan₁ := c₁
  cofan₂ := c₂
  isColimit₁ := hc₁
  isColimit₂ := hc₂
  m := mixedM c₁ c₂ hc₁
  hm a := hc₁.fac _ (.mk a)
  g₁ := 𝟙 _
  g₂ := 𝟙 _
  isPushout := IsPushout.of_id_fst

private def labelFunctor : c₂.pt ⟶ C₂ :=
  hc₂.desc (Cofan.mk C₂ (fun a ↦ toCodiscrete (fun _ ↦ a)))

private abbrev mixedLabels : c₂.pt → C₂ := (labelFunctor c₂ hc₂).obj

-- The object generator selects a genuinely different label from the two
-- coincident walking endpoints.
example (x : mixedCod false) :
    mixedLabels c₂ hc₂ ((c₂.inj false).obj x) = false := by
  have e : c₂.inj false ≫ labelFunctor c₂ hc₂ = toCodiscrete (fun _ ↦ false) := hc₂.fac _ (.mk false)
  exact congrArg (fun q : mixedCod false ⟶ C₂ ↦ q.obj x) e

example (x : mixedCod true) :
    mixedLabels c₂ hc₂ ((c₂.inj true).obj x) = true := by
  have e : c₂.inj true ≫ labelFunctor c₂ hc₂ = toCodiscrete (fun _ ↦ true) := hc₂.fac _ (.mk true)
  exact congrArg (fun q : mixedCod true ⟶ C₂ ↦ q.obj x) e

private abbrev mixedBoundary : RelativeBoundary ((𝟙 c₁.pt) ≫ mixedM c₁ c₂ hc₁) p₂ (mixedLabels c₂ hc₂) where
  old := ((𝟙 c₁.pt) ≫ mixedM c₁ c₂ hc₁) ≫ labelFunctor c₂ hc₂
  lower := labelFunctor c₂ hc₂
  old_obj := rfl
  lower_obj := rfl

private abbrev mixedBoundary' := targetBoundary targetSquare₂ (mixedBoundary c₁ c₂ hc₁ hc₂)
private abbrev mixed := mixedBatch c₁ c₂ hc₁ hc₂
private abbrev labels₂ : (mixed c₁ c₂ hc₁ hc₂).cofan₂.pt → C₂' := u₂.obj ∘ mixedLabels c₂ hc₂

private def mixedOldTerminal : IsTerminal
    (strictExtensionSpace (shrinkBoundary (mixedM c₁ c₂ hc₁) (mixedBoundary c₁ c₂ hc₁ hc₂))) :=
  strictIdentityIsTerminal _ (codiscrete_hom_ext rfl)

private def mixedOldTerminal' : IsTerminal
    (strictExtensionSpace (shrinkBoundary (mixedM c₁ c₂ hc₁) (mixedBoundary' c₁ c₂ hc₁ hc₂))) :=
  strictIdentityIsTerminal _ (codiscrete_hom_ext rfl)

-- The walking coefficient varies along the coherent interval, while the
-- added object's entire family is forced by its prescribed object label.
private def mixedCoefficient (a : Bool) :
    J ⟶ space (cellLabels (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) a) := by
  cases a
  · exact curry (snd O J) ≫
      (walkingArrowIso (cellLabels (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) false)).inv
  · exact (pointSpaceIsTerminal (cellLabels (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) true)).from J

private def mixedFamily : J ⟶ space (labels₂ c₁ c₂ hc₁ hc₂) :=
  Fan.IsLimit.lift (newCellFanIsLimit (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂))
    (mixedCoefficient c₁ c₂ hc₁ hc₂)

private def initialK : CategoryTheory.Limits.IsInitial K := by
  change CategoryTheory.Limits.IsInitial (∂Δ[0] : SSet.{0})
  rw [SSet.boundary_zero]
  exact SSet.Subcomplex.isInitialBot

private def initialKPowerTerminal (H : SSet.{0}) : IsTerminal ((ihom K).obj H) :=
  IsTerminal.ofUniqueHom
    (fun P ↦ curry ((IsInitial.isInitialObj (tensorRight P) K initialK).to H))
    (fun P f ↦ by
      apply uncurry_injective
      exact (IsInitial.isInitialObj (tensorRight P) K initialK).hom_ext _ _)

private theorem mixedFamily_compatible :
    mixedFamily c₁ c₂ hc₁ hc₂ ≫ enrichedComparison (mixed c₁ c₂ hc₁ hc₂).m p₂' (labels₂ c₁ c₂ hc₁ hc₂) =
      (mixedOldTerminal' c₁ c₂ hc₁ hc₂).from J ≫
      enrichedMatchingData (mixed c₁ c₂ hc₁ hc₂).isPushout.flip (mixedBoundary' c₁ c₂ hc₁ hc₂) := by
  apply Fan.IsLimit.hom_ext (matchingCellFanIsLimit (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) p₂')
  intro a
  cases a
  · apply (cancel_mono (walkingMatchingIso (∂Δ[0].ι) p₂'
      (cellLabels (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) false)).hom).1
    apply pullback.hom_ext
    · exact (initialKPowerTerminal J).hom_ext _ _
    · exact (IsTerminal.isTerminalObj (ihom O) _ isTerminalTensorUnit).hom_ext _ _
  · exact (objectMatchingIsTerminal p₂' (cellLabels (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) true)).hom_ext _ _

private def mixedStrictFamily : J ⟶ strictExtensionSpace (mixedBoundary' c₁ c₂ hc₁ hc₂) :=
  (enrichedSuccessor_isPullback (mixed c₁ c₂ hc₁ hc₂).isPushout.flip (mixedBoundary' c₁ c₂ hc₁ hc₂)).lift
    (mixedFamily c₁ c₂ hc₁ hc₂) ((mixedOldTerminal' c₁ c₂ hc₁ hc₂).from J)
    (mixedFamily_compatible c₁ c₂ hc₁ hc₂)

private theorem mixedStrictFamily_cell (a : Bool) :
    mixedStrictFamily c₁ c₂ hc₁ hc₂ ≫ newCoordinate (i := (mixed c₁ c₂ hc₁ hc₂).g₂)
      (mixedBoundary' c₁ c₂ hc₁ hc₂) ≫ newCellProjection (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) a =
        mixedCoefficient c₁ c₂ hc₁ hc₂ a := by
  rw [← Category.assoc]
  have he := (enrichedSuccessor_isPullback (mixed c₁ c₂ hc₁ hc₂).isPushout.flip
    (mixedBoundary' c₁ c₂ hc₁ hc₂)).lift_fst (mixedFamily c₁ c₂ hc₁ hc₂)
    ((mixedOldTerminal' c₁ c₂ hc₁ hc₂).from J) (mixedFamily_compatible c₁ c₂ hc₁ hc₂)
  change mixedStrictFamily c₁ c₂ hc₁ hc₂ ≫ _ = mixedFamily c₁ c₂ hc₁ hc₂ at he
  rw [he]
  exact Fan.IsLimit.fac (newCellFanIsLimit (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂)) _ a

-- Both aggregate matching projections are the actual original cell maps.
example (a : Bool) :
    enrichedComparison (mixed c₁ c₂ hc₁ hc₂).m p₂' (labels₂ c₁ c₂ hc₁ hc₂) ≫
      matchingCellProjection (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) p₂' a =
    newCellProjection (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) a ≫
      enrichedComparison (mixedMap a) p₂'
        (cellLabels (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) a) :=
  matchingCellProjection_comparison (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) p₂' a

-- The resulting actual enriched family retains the original object function
-- and both original strict triangle equations.
example : ∃ F : c₂.pt ⟶ power J C₂', F.obj = labels₂ c₁ c₂ hc₁ hc₂ ∧
    ((𝟙 c₁.pt) ≫ mixedM c₁ c₂ hc₁) ≫ F = (mixedBoundary' c₁ c₂ hc₁ hc₂).old ≫ constantPower J C₂' ∧
    F ≫ powerMap J p₂' = (mixedBoundary' c₁ c₂ hc₁ hc₂).lower ≫ constantPower J C₂ := by
  let F := strictExtensionEquiv (mixedBoundary' c₁ c₂ hc₁ hc₂) J (mixedStrictFamily c₁ c₂ hc₁ hc₂)
  exact ⟨F.val.val, F.val.property, F.property.1, F.property.2⟩

-- This mixed family is genuinely varying, seen on the original walking
-- characteristic map of the false-indexed cell.
example : SSet.const coherentIso.x₀ ≫ mixedStrictFamily c₁ c₂ hc₁ hc₂ ≠
    (SSet.const coherentIso.x₁ ≫ mixedStrictFamily c₁ c₂ hc₁ hc₂ : T ⟶ _) := by
  intro h
  let proj := newCoordinate (i := (mixed c₁ c₂ hc₁ hc₂).g₂) (mixedBoundary' c₁ c₂ hc₁ hc₂) ≫
    newCellProjection (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) false
  let e := walkingArrowIso (cellLabels (mixed c₁ c₂ hc₁ hc₂) (labels₂ c₁ c₂ hc₁ hc₂) false)
  have ee := congrArg (fun z : T ⟶ strictExtensionSpace (mixedBoundary' c₁ c₂ hc₁ hc₂) ↦ z ≫ proj ≫ e.hom) h
  have hh : mixedStrictFamily c₁ c₂ hc₁ hc₂ ≫ proj = mixedCoefficient c₁ c₂ hc₁ hc₂ false :=
    mixedStrictFamily_cell c₁ c₂ hc₁ hc₂ false
  have he : mixedCoefficient c₁ c₂ hc₁ hc₂ false ≫ e.hom = curry (snd O J) := by
    change (curry (snd O J) ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Category.assoc] at ee
  rw [← Category.assoc (mixedStrictFamily c₁ c₂ hc₁ hc₂), hh, he] at ee
  have eu := congrArg uncurry ee
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry] at eu
  exact Bool.false_ne_true (congrArg (fun m : O ⊗ T ⟶ J ↦ vb
    (m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, PUnit.unit))) eu)

example : Fibration (stageRestriction (mixedM c₁ c₂ hc₁) (mixedBoundary c₁ c₂ hc₁ hc₂)) :=
  generatingBatchStage_fibration (mixed c₁ c₂ hc₁ hc₂) (mixedBoundary c₁ c₂ hc₁ hc₂) mixedGenerator localData₂.sourceFibration

example : HasSimplicialHomotopyInverse
    (strictTargetMap targetSquare₂ (mixedBoundary c₁ c₂ hc₁ hc₂) (mixedBoundary' c₁ c₂ hc₁ hc₂) rfl rfl) := by
  let m := mixedM c₁ c₂ hc₁
  let b := mixedBoundary c₁ c₂ hc₁ hc₂
  let b' := mixedBoundary' c₁ c₂ hc₁ hc₂
  let _ : (strictExtensionSpace (shrinkBoundary m b)).KanComplex :=
    (isFibrant_iff_of_isTerminal (𝟙 _) (mixedOldTerminal c₁ c₂ hc₁ hc₂)).2 inferInstance
  let _ : (strictExtensionSpace (shrinkBoundary m b')).KanComplex :=
    (isFibrant_iff_of_isTerminal (𝟙 _) (mixedOldTerminal' c₁ c₂ hc₁ hc₂)).2 inferInstance
  let changeOld := stageTargetMap targetSquare₂ m b b' rfl rfl
  let _ : IsIso changeOld := isIso_of_isTerminal
    (mixedOldTerminal c₁ c₂ hc₁ hc₂) (mixedOldTerminal' c₁ c₂ hc₁ hc₂) _
  exact generatingBatchTarget_inverse (mixed c₁ c₂ hc₁ hc₂) b mixedGenerator
    targetSquare₂ b' rfl rfl localData₂ (iso_inv changeOld)

end Mixed

-- A zero-step relative cell complex on the original identity source.
private def zeroComplex : RelativeCellComplex.{0} (fun (_ : Fin 1) (_ : Bool) ↦ g) (𝟙 C) where
  toTransfiniteCompositionOfShape :=
    CategoryTheory.TransfiniteCompositionOfShape.ofComposableArrows (ComposableArrows.mk₀ C)
  attachCells j hj := (hj (fun k _ ↦ le_of_eq (Subsingleton.elim k j))).elim

private abbrev zeroBoundary : RelativeBoundary (𝟙 C) p (fun _ ↦ ()) where
  old := 𝟙 C
  lower := 𝟙 C
  old_obj := rfl
  lower_obj := rfl

example : HasSimplicialHomotopyInverse
    (strictTargetMap targetSquare zeroBoundary (targetBoundary targetSquare zeroBoundary) rfl rfl) :=
  relativeCellComplexComparison zeroComplex zeroBoundary targetSquare
    (fun _ _ ↦ inferInstanceAs (Mono r)) rfl localData

end
end LeanFormalizations.Quasicategories.StrictBatchComparisonTests
