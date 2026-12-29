module

import LeanFormalizations.Quasicategories.RelativeCellPullback

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory EnrichedCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RelativeCellPullbackTests

open RightMappingComparison FixedFunctionMappingSpace SimplicialWalkingArrow SimplicialCategoryGenerators
open KanGeneratorSquare
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev O := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev A := asSCat O
private abbrev B := asSCat I
private abbrev topVertex : O ⟶ I := stdSimplex.δ (0 : Fin 2)
private abbrev stage : A ⟶ B := walkingSimplicialArrow.map topVertex
private abbrev p : B ⟶ A := walkingSimplicialArrow.map (stdSimplex.isTerminalObj₀.from I)
private abbrev φ : B → B := id

-- This actual pushout attaches the interval hom to a nonempty old point hom,
-- along vertex 1. The given old restriction fixes that old hom at vertex 1.
private abbrev attachment : IsPushout stage (𝟙 A) (𝟙 B) stage := IsPushout.of_id_snd
private def boundary : RelativeBoundary ((𝟙 A) ≫ stage) p φ where
  old := stage
  lower := p
  old_obj := rfl
  lower_obj := rfl

-- Pointwise maximum on the standard interval: the value at the attaching
-- point 1 is fixed, while the value at vertex 0 varies with the parameter.
private def maxMap : I ⊗ I ⟶ I where
  app _ := TypeCat.ofHom fun ab ↦ stdSimplex.objMk
    ⟨fun x ↦ max ((stdSimplex.objEquiv ab.1).toOrderHom x) ((stdSimplex.objEquiv ab.2).toOrderHom x),
      fun _ _ e ↦ max_le_max ((stdSimplex.objEquiv ab.1).toOrderHom.monotone e)
        ((stdSimplex.objEquiv ab.2).toOrderHom.monotone e)⟩
  naturality _ _ _ := rfl

private abbrev iso := walkingArrowIso (D := B) φ
private def family : I ⟶ space φ := curry maxMap ≫ iso.inv

private theorem old_pre : pre φ ((𝟙 A) ≫ stage) = pre φ stage := by
  have e := restriction_congr (Category.id_comp stage) (φ := φ) (ψ := φ ∘ stage.obj) rfl rfl
  exact (restriction_rfl _ _).symm.trans (e.trans (restriction_rfl _ _))

private theorem constant_eval : uncurry (constantMap I boundary.old boundary.old_obj ≫
    (walkingArrowIso (D := B) (φ ∘ stage.obj)).hom) = fst O I ≫ topVertex := by
  rw [walkingArrowIso_hom]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, t⟩
  rfl

private theorem family_old : family ≫ pre φ ((𝟙 A) ≫ stage) = constantMap I boundary.old boundary.old_obj := by
  rw [old_pre]
  apply (cancel_mono (walkingArrowIso (D := B) (φ ∘ stage.obj)).hom).1
  apply uncurry_injective
  erw [Category.assoc, walkingArrowIso_pre φ topVertex, family, Category.assoc (curry maxMap),
    iso.inv_hom_id_assoc, uncurry_pre_app, uncurry_curry, constant_eval]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, t⟩
  apply stdSimplex.objEquiv.injective
  ext x
  change (max ((stdSimplex.objEquiv (topVertex.app d a)).toOrderHom x)
    ((stdSimplex.objEquiv t).toOrderHom x)).val = ((stdSimplex.objEquiv (topVertex.app d a)).toOrderHom x).val
  have h : (stdSimplex.objEquiv (topVertex.app d a)).toOrderHom x = 1 := by
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv a).toOrderHom x) = 1
    have e : (stdSimplex.objEquiv a).toOrderHom x = 0 := by
      change (_ : Fin 1) = 0
      exact Subsingleton.elim _ _
    rw [e]
    rfl
  have hle : (stdSimplex.objEquiv t).toOrderHom x ≤ (1 : Fin 2) := Fin.le_last _
  rw [h, max_eq_left hle]

private theorem family_lower : family ≫ post φ p = constantMap I boundary.lower boundary.lower_obj := by
  apply (cancel_mono (walkingArrowIso (D := A) (p.obj ∘ φ)).hom).1
  exact (IsTerminal.isTerminalObj (ihom I) _ stdSimplex.isTerminalObj₀).hom_ext _ _

private def varying : I ⟶ strictExtensionSpace boundary :=
  strictExtensionOfMap boundary family family_old family_lower

private abbrev square := walkingSuccessor_isPullback attachment boundary
private abbrev oldParameter := varying ≫ stageRestriction stage boundary
private abbrev eval := walkingNewCoordinate (i := 𝟙 B) boundary
private abbrev newHom := varying ≫ eval
private def glued : I ⟶ strictExtensionSpace boundary := square.lift newHom oldParameter (by
  erw [Category.assoc, Category.assoc]
  exact congrArg (varying ≫ ·) square.w)

example : glued ≫ eval = newHom := square.lift_fst ..
example : glued ≫ stageRestriction stage boundary = oldParameter := square.lift_snd ..
private theorem glued_eq : glued = varying := square.hom_ext (square.lift_fst ..) (square.lift_snd ..)

-- The original triangles are still the actual strict triangles of the glued family.
example : let F := strictExtensionEquiv boundary I glued
    ((𝟙 A) ≫ stage).comp SSet F.val.val = boundary.old.comp SSet (constantPower I B) ∧
    F.val.val.comp SSet (powerMap I p) = boundary.lower.comp SSet (constantPower I A) :=
  (strictExtensionEquiv boundary I glued).property

private abbrev pt (v : Fin 2) : O ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm v)

private theorem newHom_eq : newHom = curry maxMap := by
  change varying ≫ (strictExtensionForget boundary ≫ pre φ (𝟙 B)) ≫
    (walkingArrowIso (D := B) (φ ∘ (𝟙 B : B ⟶ B).obj)).hom = _
  rw [← Category.assoc, ← Category.assoc, varying, strictExtensionOfMap_forget]
  rw [pre_id, Category.comp_id]
  change family ≫ iso.hom = _
  rw [family, Category.assoc, Iso.inv_hom_id, Category.comp_id]

-- The two parameter endpoints agree after restriction to the old extension space.
private theorem oldForget : oldParameter ≫ strictExtensionForget (shrinkBoundary stage boundary) =
    constantMap I (shrinkBoundary stage boundary).old (shrinkBoundary stage boundary).old_obj := by
  have h := strictExtension_pre (shrinkBoundary stage boundary) oldParameter
  rw [pre_id, Category.comp_id] at h
  exact h

example : pt 0 ≫ oldParameter = pt 1 ≫ oldParameter := by
  apply strictExtension_hom_ext
  rw [Category.assoc (pt 0) oldParameter, Category.assoc (pt 1) oldParameter, oldForget,
    constantMap_natural, constantMap_natural]

-- The actual new hom coordinate of the glued family distinguishes the two
-- parameter endpoints, even though the old strict source triangle is fixed.
example : pt 0 ≫ glued ≠ pt 1 ≫ glued := by
  intro equality
  have e := congrArg (fun q : O ⟶ strictExtensionSpace boundary ↦ q ≫ eval) equality
  rw [glued_eq, Category.assoc, Category.assoc] at e
  change pt 0 ≫ newHom = pt 1 ≫ newHom at e
  rw [newHom_eq] at e
  have he := congrArg uncurry e
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry] at he
  let z : (I ⊗ O) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun m : I ⊗ O ⟶ I ↦
    stdSimplex.obj₀Equiv (m.app _ z)) he)

end
end LeanFormalizations.Quasicategories.RelativeCellPullbackTests
