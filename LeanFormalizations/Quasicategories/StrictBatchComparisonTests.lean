module

import LeanFormalizations.Quasicategories.RelativeCellComplexComparison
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

end TwoCells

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
