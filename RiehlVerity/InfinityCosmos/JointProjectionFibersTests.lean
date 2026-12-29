module

import RiehlVerity.InfinityCosmos.JointProjectionFibers
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

/-! At every actual vertex, without assuming a compatible class, exercise
both fiber comparisons for each native model functor. -/

open CategoryTheory Limits SimplicialCategory SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace LeanFormalizations.JointProjectionFibersTests

open InfinityCosmos Quasicategories HomotopyTwoCategory CompleteSegalSpaces JointProjectionFibers

section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "V" => (eligibleCounitRepresentatives f g : SSet)
local notation "J" => jointAdjunctionRepresentatives f g

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

local notation "Ff" => CategoryTheory.Functor.obj (mapHom F X Y) f
local notation "Fg" => CategoryTheory.Functor.obj (mapHom F Y X) g
local notation "um" => eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY
local notation "vm" => eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY
local notation "res" => jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY
local notation "J'" => jointAdjunctionRepresentatives Ff Fg


private def FixUnit : Prop :=
  ∀ z : Δ[0] ⟶ U, ∃ (A B : SSet.{v}) (i : A ⟶ (J : SSet.{v}))
    (j : B ⟶ (J' : SSet.{v})) (m : A ⟶ B),
    IsPullback i (stdSimplex.isTerminalObj₀.from _) (unit f g) z ∧
    IsPullback j (stdSimplex.isTerminalObj₀.from _) (unit Ff Fg) (z ≫ um) ∧
    m ≫ j = i ≫ res ∧ IsPullback (i ≫ counit f g) m vm (j ≫ counit Ff Fg) ∧
    HasSimplicialHomotopyInverse m

private theorem testUnit : FixUnit f g F hXX hXY hYX hYY := by
  intro z
  obtain ⟨c, hc⟩ := (unit_bijective f g).surjective (π₀.mk (SSet.yonedaEquiv z))
  obtain ⟨i, j, m, hi, ei, hj, ej, h, pb, inv⟩ :=
    compareUnit f g F hXX hXY hYX hYY c z hc.symm
  refine ⟨_, _, i, j, m, hi, hj, h, ?_, inv⟩
  rw [ei, ej]
  exact pb

private def FixCounit : Prop :=
  ∀ z : Δ[0] ⟶ V, ∃ (A B : SSet.{v}) (i : A ⟶ (J : SSet.{v}))
    (j : B ⟶ (J' : SSet.{v})) (m : A ⟶ B),
    IsPullback i (stdSimplex.isTerminalObj₀.from _) (counit f g) z ∧
    IsPullback j (stdSimplex.isTerminalObj₀.from _) (counit Ff Fg) (z ≫ vm) ∧
    m ≫ j = i ≫ res ∧ IsPullback (i ≫ unit f g) m um (j ≫ unit Ff Fg) ∧
    HasSimplicialHomotopyInverse m

private theorem testCounit : FixCounit f g F hXX hXY hYX hYY := by
  intro z
  obtain ⟨c, hc⟩ := (counit_bijective f g).surjective (π₀.mk (SSet.yonedaEquiv z))
  obtain ⟨i, j, m, hi, ei, hj, ej, h, pb, inv⟩ :=
    compareCounit f g F hXX hXY hYX hYY c z hc.symm
  refine ⟨_, _, i, j, m, hi, hj, h, ?_, inv⟩
  rw [ei, ej]
  exact pb

end

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance css (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance qcat (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

theorem row {X Y : CompleteSegalSpace.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X) :
    FixUnit f g rowZeroNativeEnrichedFunctor
      (rowZeroNative_hom_categoricalEquivalence X X)
      (rowZeroNative_hom_categoricalEquivalence X Y)
      (rowZeroNative_hom_categoricalEquivalence Y X)
      (rowZeroNative_hom_categoricalEquivalence Y Y) ∧
    FixCounit f g rowZeroNativeEnrichedFunctor
      (rowZeroNative_hom_categoricalEquivalence X X)
      (rowZeroNative_hom_categoricalEquivalence X Y)
      (rowZeroNative_hom_categoricalEquivalence Y X)
      (rowZeroNative_hom_categoricalEquivalence Y Y) :=
  ⟨testUnit _ _ _ _ _ _ _, testCounit _ _ _ _ _ _ _⟩

theorem nerve {X Y : QCat.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X) :
    FixUnit f g coherentNerveNativeEnrichedFunctor
      (coherentNerveNative_hom_categoricalEquivalence X X)
      (coherentNerveNative_hom_categoricalEquivalence X Y)
      (coherentNerveNative_hom_categoricalEquivalence Y X)
      (coherentNerveNative_hom_categoricalEquivalence Y Y) ∧
    FixCounit f g coherentNerveNativeEnrichedFunctor
      (coherentNerveNative_hom_categoricalEquivalence X X)
      (coherentNerveNative_hom_categoricalEquivalence X Y)
      (coherentNerveNative_hom_categoricalEquivalence Y X)
      (coherentNerveNative_hom_categoricalEquivalence Y Y) :=
  ⟨testUnit _ _ _ _ _ _ _, testCounit _ _ _ _ _ _ _⟩

end LeanFormalizations.JointProjectionFibersTests
