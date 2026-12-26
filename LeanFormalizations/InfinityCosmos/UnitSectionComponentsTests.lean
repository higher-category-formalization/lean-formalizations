module

import LeanFormalizations.InfinityCosmos.UnitSectionComponents
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Component graph of an actual section in both native models

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.UnitSectionComponentsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open UnitChoices HomotopicalAlgebra MorphismProperty Limits
open scoped SSet.modelCategoryQuillen

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V


variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

theorem graph :
    ∃ (s : (eligibleUnitRepresentatives f g : SSet) ⟶ obj f g)
      (t : (eligibleUnitRepresentatives f g : SSet) ⟶
        (eligibleCounitRepresentatives f g : SSet)),
      Function.Bijective (mapπ₀ t) ∧
      s ≫ CartesianMonoidalCategory.lift (unit f g) (toCounit f g) =
        CartesianMonoidalCategory.lift (𝟙 _) t ∧
      s ≫ counit f g = t ≫ (eligibleCounitRepresentatives f g).ι := by
  obtain ⟨t, h, s, a, b⟩ := exists_section_graph f g
  refine ⟨s, t, h, ?_, ?_⟩
  · rw [CartesianMonoidalCategory.comp_lift, a, b]
  · rw [← b, Category.assoc, toCounit_ι]

theorem css :
    let k := imageArrow E f
    let l := imageArrow E g
    ∃ t : (eligibleUnitRepresentatives k l : SSet) ⟶
        (eligibleCounitRepresentatives k l : SSet),
      Function.Bijective (mapπ₀ t) ∧ ∀ x y, mapπ₀ t x = y ↔
        ∃ a : Bicategory.Adjunction k l,
          a.unit = (eligibleUnitComponentsEquiv k l x).val ∧
          a.counit = (eligibleCounitComponentsEquiv k l y).val := by
  intro k l
  obtain ⟨t, h, s, a, rfl⟩ := exists_section_graph k l
  exact ⟨_, h, section_graph_iff k l s a⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (x : π₀ (eligibleUnitRepresentatives i i : SSet))
      (y : π₀ (eligibleCounitRepresentatives i i : SSet)),
      ∀ s : (eligibleUnitRepresentatives i i : SSet) ⟶ obj i i,
        s ≫ unit i i = 𝟙 _ → mapπ₀ (s ≫ toCounit i i) x = y := by
  let a := Bicategory.Adjunction.id (of A)
  obtain ⟨x, hx⟩ := (eligibleUnitComponentsEquiv i i).surjective ⟨a.unit, a, rfl⟩
  obtain ⟨y, hy⟩ := (eligibleCounitComponentsEquiv i i).surjective ⟨a.counit, a, rfl⟩
  exact ⟨x, y, fun s hs ↦ (section_graph_iff i i s hs x y).mpr
    ⟨a, (congrArg Subtype.val hx).symm, (congrArg Subtype.val hy).symm⟩⟩

end

end LeanFormalizations.UnitSectionComponentsTests
