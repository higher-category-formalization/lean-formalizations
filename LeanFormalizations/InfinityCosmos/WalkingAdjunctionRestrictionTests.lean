module

import LeanFormalizations.InfinityCosmos.WalkingAdjunctionRestriction

open CategoryTheory EnrichedCategory Opposite MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunctionRestrictionTests

open WalkingAdjunction Quasicategories.FixedFunctionMappingSpace

noncomputable section

theorem identity : boundary (EnrichedFunctor.id SSet Adj.{u}) = generators := rfl

theorem words :
    (arrows high low 0 generators.left).word = [0, 1] ∧
    (arrows low high 0 generators.right).word = [1, 0] ∧
    (arrows high high 1 generators.η.edge).word = [2, 1, 2] ∧
    (arrows low low 1 generators.ε.edge).word = [0, 1, 0] :=
  ⟨rfl, rfl, rfl, rfl⟩

private abbrev labels : Adj.{u} → Adj.{u} := fun _ ↦ high

private def collapse (K : SSet.{u}) : Fixed (C := Adj) (D := Adj) labels K :=
  ⟨{ obj := labels
     map _ _ := CartesianMonoidalCategory.toUnit _ ≫ powerId K high
     map_id _ := by
       apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
       rfl
     map_comp _ _ _ := by
       apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
       apply Functor.functorHom_ext; intro e q; apply ConcreteCategory.hom_ext; intro k
       rfl }, rfl⟩

private def constant (K : SSet.{u}) : K ⟶ space (C := Adj) (D := Adj) labels :=
  (represent labels K).symm (collapse K)

theorem coincident (K : SSet.{u}) :
    (familyBoundary (constant K)).η.edge = (familyBoundary (constant K)).ε.edge := by
  unfold familyBoundary constant
  rw [Equiv.apply_symm_apply]
  rfl

theorem change_parameter {K L : SSet.{u}} (i : K ⟶ L) :
    familyBoundary (i ≫ constant L) =
      (fixedBoundary (collapse L)).map (restrictPower i Adj) := by
  rw [familyBoundary_natural]
  unfold familyBoundary constant
  rw [Equiv.apply_symm_apply]

end

end LeanFormalizations.WalkingAdjunctionRestrictionTests
