module

import LeanFormalizations.Quasicategories.FixedFamilyColimits
import LeanFormalizations.Quasicategories.WalkingArrowCellComplex
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory EnrichedCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.FixedFamilyColimitsTests

open RightMappingComparison FixedFunctionMappingSpace SimplicialWalkingArrow SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev K := (Λ[2, 1] : SSet.{0})
private abbrev H := (Δ[2] : SSet.{0}) ⊗ I
private abbrev p₀ (j : Fin 2) : (Δ[0] : SSet.{0}) ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm j)
private def labels : asSCat K → asSCat H
  | .source => .source
  | .target => .target
private abbrev wholeIso := walkingArrowIso (D := asSCat H) labels
private def family : I ⟶ space labels := curry ((Λ[2, 1].ι : K ⟶ Δ[2]) ▷ I) ≫ wholeIso.inv

private abbrev leftLeg := walkingSimplicialArrow.map horn₂₁.ι₀₁.{0}
private abbrev rightLeg := walkingSimplicialArrow.map horn₂₁.ι₁₂.{0}
private abbrev po := walkingSimplicialArrow.map_isPushout horn₂₁.isPushout.{0}
private abbrev square := pushoutMapping_isPullback po labels
private abbrev leftFamily := family ≫ pre labels leftLeg
private abbrev rightFamily := family ≫ pre labels rightLeg

-- The two enriched edges are attached at their common vertex. The glued map
-- is the actual lift of these two parameterized families in the pullback square.
set_option backward.isDefEq.respectTransparency false in
private def glued : I ⟶ space labels := square.lift leftFamily rightFamily (by
  dsimp only [leftFamily, rightFamily]
  erw [Category.assoc, Category.assoc]
  exact congrArg (family ≫ ·) square.w)

example : glued ≫ pre labels leftLeg = leftFamily := square.lift_fst ..
example : glued ≫ pre labels rightLeg = rightFamily := square.lift_snd ..

private theorem glued_eq : glued = family :=
  square.hom_ext (square.lift_fst ..) (square.lift_snd ..)

-- Both original pieces retain their original simplicial arrow coordinates.
private theorem left_coordinate : uncurry (glued ≫ pre labels leftLeg ≫
      (walkingArrowIso (D := asSCat H) (labels ∘ leftLeg.obj)).hom) =
    (horn₂₁.ι₀₁.{0} ▷ I) ≫ ((Λ[2, 1].ι : K ⟶ Δ[2]) ▷ I) := by
  erw [glued_eq, walkingArrowIso_pre labels horn₂₁.ι₀₁, family,
    Category.assoc (curry _), wholeIso.inv_hom_id_assoc, uncurry_pre_app, uncurry_curry]
  rfl

private theorem right_coordinate : uncurry (glued ≫ pre labels rightLeg ≫
      (walkingArrowIso (D := asSCat H) (labels ∘ rightLeg.obj)).hom) =
    (horn₂₁.ι₁₂.{0} ▷ I) ≫ ((Λ[2, 1].ι : K ⟶ Δ[2]) ▷ I) := by
  erw [glued_eq, walkingArrowIso_pre labels horn₂₁.ι₁₂, family,
    Category.assoc (curry _), wholeIso.inv_hom_id_assoc, uncurry_pre_app, uncurry_curry]
  rfl

private theorem parameter_coordinate (k : Fin 2) :
    uncurry (p₀ k ≫ glued ≫ wholeIso.hom) =
      (K ◁ p₀ k) ≫ ((Λ[2, 1].ι : K ⟶ Δ[2]) ▷ I) := by
  erw [glued_eq, family, Category.assoc (curry _), wholeIso.inv_hom_id, Category.comp_id,
    uncurry_natural_left, uncurry_curry]
  rfl

example : p₀ 0 ≫ glued ≠ p₀ 1 ≫ glued := by
  intro equality
  have e := congrArg (fun m ↦ uncurry (m ≫ wholeIso.hom)) equality
  simp only [Category.assoc, parameter_coordinate] at e
  let z : (K ⊗ (Δ[0] : SSet.{0})) _⦋0⦌ :=
    (horn₂₁.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 0)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun m : K ⊗ (Δ[0] : SSet.{0}) ⟶ H ↦
    stdSimplex.obj₀Equiv (m.app _ z).2) e)

example : uncurry (glued ≫ pre labels leftLeg ≫
      (walkingArrowIso (D := asSCat H) (labels ∘ leftLeg.obj)).hom) ≠
    uncurry (glued ≫ pre labels rightLeg ≫
      (walkingArrowIso (D := asSCat H) (labels ∘ rightLeg.obj)).hom) := by
  intro equality
  have e := left_coordinate.symm.trans (equality.trans right_coordinate)
  let z : (I ⊗ I) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun m : I ⊗ I ⟶ H ↦
    stdSimplex.obj₀Equiv (m.app _ z).1) e)

-- The same actual pushout also supports coincident attaching labels.
private def loopLabels : asSCat K → pointShape.{0} := fun _ ↦ PUnit.unit
private abbrev leftFace := walkingSimplicialArrow.map (stdSimplex.{0}.δ (0 : Fin 2))
private abbrev rightFace := walkingSimplicialArrow.map (stdSimplex.{0}.δ (1 : Fin 2))

example : loopLabels .source = loopLabels .target := rfl

example : IsPullback (pre loopLabels leftLeg) (pre loopLabels rightLeg)
    (pre (loopLabels ∘ leftLeg.obj) leftFace)
    (restriction rightFace (loopLabels ∘ rightLeg.obj) ((loopLabels ∘ leftLeg.obj) ∘ leftFace.obj)
      (congrArg (fun q : asSCat (Δ[0] : SSet.{0}) ⟶ asSCat K ↦ loopLabels ∘ q.obj) po.w.symm)) :=
  pushoutMapping_isPullback po loopLabels

end
end LeanFormalizations.Quasicategories.FixedFamilyColimitsTests
