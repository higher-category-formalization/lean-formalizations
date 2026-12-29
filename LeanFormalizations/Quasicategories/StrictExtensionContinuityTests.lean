module

import LeanFormalizations.Quasicategories.StrictExtensionContinuity
import LeanFormalizations.Quasicategories.WalkingArrowCellComplex
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.StrictExtensionContinuityTests

open RightMappingComparison FixedFunctionMappingSpace SimplicialWalkingArrow SimplicialCategoryGenerators
open EnrichedColimitObjects
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev O := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev H := (Λ[2, 1] : SSet.{0})
private abbrev R := asSCat O
private abbrev V := asSCat I
private abbrev P := asSCat H
private abbrev D := unitHoms Unit
private abbrev leftFace := walkingSimplicialArrow.map (stdSimplex.{0}.δ (0 : Fin 2))
private abbrev rightFace := walkingSimplicialArrow.map (stdSimplex.{0}.δ (1 : Fin 2))
private abbrev leftLeg := walkingSimplicialArrow.map horn₂₁.ι₀₁.{0}
private abbrev rightLeg := walkingSimplicialArrow.map horn₂₁.ι₁₂.{0}
private abbrev po := walkingSimplicialArrow.map_isPushout horn₂₁.isPushout.{0}
private abbrev F := span leftFace rightFace
private abbrev c := po.cocone
private abbrev p : V ⟶ D := toCodiscrete (fun _ ↦ ())
private abbrev lower : P ⟶ D := toCodiscrete (fun _ ↦ ())
private def φ : P → V
  | .source => .source
  | .target => .target

-- The common source is the shared forward point, with its actual maps into
-- the two walking-arrow pieces. Each label is independently prescribed.
private def source : (Functor.const WalkingSpan).obj R ⟶ F where
  app j := match j with
    | .zero => 𝟙 R
    | .left => leftFace
    | .right => rightFace
  naturality := by
    intro j k f
    change WalkingSpan.Hom j k at f
    cases f with
    | id j => dsimp; cat_disch
    | init j => cases j <;> rfl

private def labels (j : WalkingSpan) : F.obj j → V := match j with
  | .zero => leftFace.obj
  | .left => id
  | .right => id

private def data : RelativeBoundaryDiagram F R p where
  source := source
  labels := labels
  labels_comp := by
    intro j k f
    change WalkingSpan.Hom j k at f
    cases f with
    | id j => rfl
    | init j => cases j <;> rfl
  old := leftFace
  old_obj := by rintro (⟨⟩ | ⟨⟨⟩⟩) <;> rfl
  lower := c.ι ≫ (Functor.const WalkingSpan).map lower
  lower_obj := by rintro (⟨⟩ | ⟨⟨⟩⟩) <;> rfl

private def boundary : RelativeBoundary (leftFace ≫ leftLeg) p φ where
  old := leftFace
  lower := lower
  old_obj := by funext x; cases x <;> rfl
  lower_obj := rfl

private theorem compatible : data.CompatibleCocone c boundary where
  source j := by
    rcases j with ⟨⟩ | ⟨⟨⟩⟩
    · exact Category.id_comp _
    · rfl
    · exact po.w.symm
  labels j := by rcases j with ⟨⟩ | ⟨⟨⟩⟩ <;> funext x <;> cases x <;> rfl
  old := rfl
  lower _ := rfl

-- Maximum gives the varying left-edge family, fixed on its shared endpoint 1.
private def maxMap : I ⊗ I ⟶ I where
  app _ := TypeCat.ofHom fun ab ↦ stdSimplex.objMk
    ⟨fun x ↦ max ((stdSimplex.objEquiv ab.1).toOrderHom x) ((stdSimplex.objEquiv ab.2).toOrderHom x),
      fun _ _ e ↦ max_le_max ((stdSimplex.objEquiv ab.1).toOrderHom.monotone e)
        ((stdSimplex.objEquiv ab.2).toOrderHom.monotone e)⟩
  naturality _ _ _ := rfl
private abbrev bLeft := data.boundary .left
private abbrev bRight := data.boundary .right
private abbrev bZero := data.boundary .zero
private abbrev arrowIso := walkingArrowIso (D := V) (data.labels .left)
private def leftFamily : I ⟶ space (data.labels .left) := curry maxMap ≫ arrowIso.inv

private theorem leftConstant_eval : uncurry (constantMap I bLeft.old bLeft.old_obj ≫
    (walkingArrowIso (D := V) (data.labels .left ∘ leftFace.obj)).hom) =
      fst O I ≫ stdSimplex.δ (0 : Fin 2) := by
  rw [walkingArrowIso_hom]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, t⟩
  rfl

private theorem left_old : leftFamily ≫ pre (data.labels .left) (data.source.app .left) =
    constantMap I bLeft.old bLeft.old_obj := by
  apply (cancel_mono (walkingArrowIso (D := V) (data.labels .left ∘ leftFace.obj)).hom).1
  apply uncurry_injective
  change uncurry (leftFamily ≫ pre (data.labels .left) leftFace ≫ _) = _
  erw [Category.assoc, walkingArrowIso_pre (data.labels .left) (stdSimplex.δ (0 : Fin 2))]
  erw [arrowIso.inv_hom_id_assoc, uncurry_pre_app, uncurry_curry, leftConstant_eval]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, t⟩
  apply stdSimplex.objEquiv.injective
  ext x
  change (max ((stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app d a)).toOrderHom x)
    ((stdSimplex.objEquiv t).toOrderHom x)).val = ((stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app d a)).toOrderHom x).val
  have he : (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app d a)).toOrderHom x = 1 := by
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv a).toOrderHom x) = 1
    have h : (stdSimplex.objEquiv a).toOrderHom x = 0 := by
      change (_ : Fin 1) = 0
      exact Subsingleton.elim _ _
    rw [h]
    rfl
  have hle : (stdSimplex.objEquiv t).toOrderHom x ≤ (1 : Fin 2) := Fin.le_last _
  rw [he, max_eq_left hle]

private theorem left_lower : leftFamily ≫ post (data.labels .left) p = constantMap I bLeft.lower bLeft.lower_obj := by
  apply (cancel_mono (walkingArrowIso (D := D) (p.obj ∘ data.labels .left)).hom).1
  exact (IsTerminal.isTerminalObj (ihom I) _ isTerminalTensorUnit).hom_ext _ _

private def leftStrict : I ⟶ strictExtensionSpace bLeft :=
  strictExtensionOfMap bLeft leftFamily left_old left_lower

-- The right piece is chosen independently to be constant at 1.
private abbrev rightFunctor : V ⟶ V := walkingSimplicialArrow.map (SSet.const (stdSimplex.obj₀Equiv.symm 1))
private theorem right_restriction : rightFace ≫ rightFunctor = leftFace := by
  rw [← Functor.map_comp, SSet.comp_const, ← stdSimplex.δ_zero_eq_const]

private def rightStrict : I ⟶ strictExtensionSpace bRight := by
  refine strictExtensionOfMap bRight (constantMap I rightFunctor (by funext x; cases x <;> rfl)) ?_ ?_
  · apply represent_hom_ext
    rw [represent_pre, represent_constantMap, represent_constantMap]
    change rightFace ≫ (rightFunctor ≫ constantPower I V) = leftFace ≫ constantPower I V
    rw [← Category.assoc, right_restriction]
  · apply represent_hom_ext
    rw [constantMap_post, represent_constantMap, represent_constantMap]
    exact congrArg (fun t : V ⟶ D ↦ t ≫ constantPower I D) (codiscrete_hom_ext rfl)

private def zeroTerminal : IsTerminal (strictExtensionSpace bZero) :=
  strictIdentityIsTerminal bZero (codiscrete_hom_ext rfl)

-- The two independent strict families agree on the shared stage, which has
-- the prescribed old-source identity extension terminal.
private def localFamilies : Cone data.inverseDiagram where
  pt := I
  π :=
    { app := fun j ↦ by
        rcases j with ⟨⟨⟩⟩ | ⟨⟨⟨⟩⟩⟩
        · exact zeroTerminal.from I
        · exact leftStrict
        · exact rightStrict
      naturality := by
        rintro ⟨x⟩ ⟨y⟩ ⟨f⟩
        change WalkingSpan.Hom y x at f
        cases f with
        | id j =>
          change 𝟙 I ≫ _ = _ ≫ data.inverseDiagram.map (𝟙 _)
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        | init j => exact zeroTerminal.hom_ext _ _ }

private abbrev limitWitness := data.extensionConeIsLimit compatible po.isColimit
private def globalFamily : I ⟶ strictExtensionSpace boundary := limitWitness.lift localFamilies

example : globalFamily ≫ data.coneLeg compatible .left = leftStrict := limitWitness.fac localFamilies (op .left)
example : globalFamily ≫ data.coneLeg compatible .right = rightStrict := limitWitness.fac localFamilies (op .right)

-- Both prescribed triangles of the glued global powered-target functor hold.
example : let G := strictExtensionEquiv boundary I globalFamily
    (leftFace ≫ leftLeg).comp SSet G.val.val = boundary.old.comp SSet (constantPower I V) ∧
      G.val.val.comp SSet (powerMap I p) = boundary.lower.comp SSet (constantPower I D) :=
  (strictExtensionEquiv boundary I globalFamily).property

-- A distinct parameter endpoint on the left cannot become equal after gluing.
private abbrev pt (v : Fin 2) : O ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm v)
private theorem left_eval : leftStrict ≫ strictExtensionForget bLeft ≫ arrowIso.hom = curry maxMap := by
  rw [← Category.assoc, leftStrict, strictExtensionOfMap_forget, leftFamily, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

example : pt 0 ≫ globalFamily ≠ pt 1 ≫ globalFamily := by
  intro e
  have fac := limitWitness.fac localFamilies (op WalkingSpan.left)
  change globalFamily ≫ data.coneLeg compatible .left = leftStrict at fac
  have h' := congrArg (fun z : O ⟶ strictExtensionSpace boundary ↦
    z ≫ data.coneLeg compatible .left) e
  rw [Category.assoc, Category.assoc, fac] at h'
  have he := congrArg (· ≫ strictExtensionForget bLeft ≫ arrowIso.hom) h'
  rw [Category.assoc, Category.assoc, left_eval] at he
  have he' := congrArg uncurry he
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry] at he'
  let z : (I ⊗ O) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  exact Bool.false_ne_true (congrArg (fun m : I ⊗ O ⟶ I ↦ decide (stdSimplex.obj₀Equiv (m.app _ z) = 1)) he')

-- Change the upper target to the walking point, keeping the lower target.
-- Gluing the compared stage families gives the actual compared global family.
private abbrev V' := asSCat O
private abbrev upper : V ⟶ V' := walkingSimplicialArrow.map (stdSimplex.isTerminalObj₀.from I)
private abbrev p' : V' ⟶ D := toCodiscrete (fun _ ↦ ())
private theorem targetSquare : CommSq p upper (𝟙 D) p' := ⟨codiscrete_hom_ext rfl⟩
private abbrev data' := data.targetDiagram targetSquare
private abbrev boundary' := targetBoundary targetSquare boundary
private theorem compatible' : data'.CompatibleCocone c boundary' := compatible.target data targetSquare
private abbrev compare := strictTargetMap targetSquare boundary boundary' rfl rfl
private def comparedFamilies : Cone data'.inverseDiagram :=
  (Cone.postcompose (data.inverseTargetMap targetSquare)).obj localFamilies
private abbrev comparedLimit := data'.extensionConeIsLimit compatible' po.isColimit
private def comparedGlobal : I ⟶ strictExtensionSpace boundary' := comparedLimit.lift comparedFamilies

example : globalFamily ≫ compare = comparedGlobal := by
  apply comparedLimit.hom_ext
  intro j
  have orig := limitWitness.fac localFamilies j
  have changed := comparedLimit.fac comparedFamilies j
  change globalFamily ≫ data.coneLeg compatible j.unop = localFamilies.π.app j at orig
  change comparedGlobal ≫ data'.coneLeg compatible' j.unop =
    localFamilies.π.app j ≫ (data.inverseTargetMap targetSquare).app j at changed
  change (globalFamily ≫ compare) ≫ data'.coneLeg compatible' j.unop = _
  calc
    _ = globalFamily ≫ (compare ≫ data'.coneLeg compatible' j.unop) := Category.assoc ..
    _ = globalFamily ≫ (data.coneLeg compatible j.unop ≫ (data.inverseTargetMap targetSquare).app j) :=
      congrArg (globalFamily ≫ ·) (data.extensionCone_target compatible targetSquare j.unop)
    _ = (globalFamily ≫ data.coneLeg compatible j.unop) ≫ (data.inverseTargetMap targetSquare).app j :=
      (Category.assoc ..).symm
    _ = localFamilies.π.app j ≫ (data.inverseTargetMap targetSquare).app j :=
      congrArg (· ≫ (data.inverseTargetMap targetSquare).app j) orig
    _ = _ := changed.symm

end
end LeanFormalizations.Quasicategories.StrictExtensionContinuityTests
