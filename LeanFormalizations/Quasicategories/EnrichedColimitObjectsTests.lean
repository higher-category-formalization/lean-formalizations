module

import LeanFormalizations.Quasicategories.EnrichedColimitObjects
import LeanFormalizations.Quasicategories.WalkingArrowCellComplex

open CategoryTheory Limits EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.EnrichedColimitObjectsTests

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators EnrichedColimitObjects
attribute [local instance] enrichedFunctorCategory
noncomputable section

-- The actual adjunction classifies two distinct object labels.
example : (objectsAdjunction.homEquiv (asSCat (Δ[1] : SSet.{0})) Bool
    (↾fun x ↦ match x with | .source => false | .target => true)).obj .source ≠
    (objectsAdjunction.homEquiv (asSCat (Δ[1] : SSet.{0})) Bool
    (↾fun x ↦ match x with | .source => false | .target => true)).obj .target := by
  rw [objectsAdjunction_homEquiv]
  exact Bool.false_ne_true

private abbrev I := (Δ[1] : SSet.{0})
private abbrev U := 𝟙_ SSet.{0}
private abbrev collapse : I ⟶ U := toUnit I
private abbrev sectionMap : U ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 0)
private abbrev old := unitHoms Unit
private abbrev attaching : asSCat I ⟶ old := toCodiscrete (fun _ ↦ ())
private abbrev newLeg : asSCat U ⟶ old := toCodiscrete (fun _ ↦ ())

-- This is an actual pushout, with the nonidentity forward-hom collapse on one
-- side, and with both endpoints sent to the same object by the attaching functor.
private theorem collapsePushout : IsPushout attaching (walkingSimplicialArrow.map collapse)
    (𝟙 old) newLeg := by
  have h : walkingSimplicialArrow.map sectionMap ≫ walkingSimplicialArrow.map collapse = 𝟙 _ := by
    rw [← Functor.map_comp, toUnit_unique (sectionMap ≫ collapse) (𝟙 U), CategoryTheory.Functor.map_id]
  exact @IsPushout.of_vert_isIso_epi SCat.{0} enrichedFunctorCategory _ _ _ _ attaching
    (walkingSimplicialArrow.map collapse) (𝟙 old) newLeg (epi_of_epi_fac h) inferInstance
    ⟨codiscrete_hom_ext rfl⟩

example : attaching.obj .source = attaching.obj .target := rfl

example : Function.Bijective (show EnrichedFunctor SSet.{0} old old from 𝟙 old).obj :=
  walkingArrow_attachment_objects_bijective collapsePushout

example : collapse ≫ sectionMap ≠ 𝟙 I := by
  intro h
  have e := congrArg (fun f : I ⟶ I ↦ stdSimplex.obj₀Equiv
    (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) h
  exact (by decide : (0 : Fin 2) ≠ 1) e

-- An actual positive-dimensional cell attachment with two distinct endpoint labels.
example : Function.Bijective (walkingSimplicialArrow.map horn₂₁.ι₀₁.{0}).obj :=
  walkingArrow_attachment_objects_bijective (walkingSimplicialArrow.map_isPushout horn₂₁.isPushout.{0})

-- In a supplied boundary attachment adjoining a loop to the unique old object,
-- the original point is the unique object of the actual chosen pushout.
private abbrev bnd := (boundary 0 : (Δ[0] : SSet.{0}).Subcomplex).ι
private abbrev loopAttach : asSCat (boundary 0 : SSet.{0}) ⟶ old := toCodiscrete (fun _ ↦ ())

example [HasPushout loopAttach (walkingSimplicialArrow.map bnd)]
    (x : (pushout loopAttach (walkingSimplicialArrow.map bnd) : SCat.{0})) :
    x = (pushout.inl loopAttach (walkingSimplicialArrow.map bnd)).obj () := by
  obtain ⟨y, hy⟩ := (walkingArrow_attachment_objects_bijective
    (IsPushout.of_hasPushout loopAttach (walkingSimplicialArrow.map bnd))).2 x
  cases y
  exact hy.symm

end
end LeanFormalizations.Quasicategories.EnrichedColimitObjectsTests
