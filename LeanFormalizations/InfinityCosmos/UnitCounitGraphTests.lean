module

import LeanFormalizations.InfinityCosmos.UnitCounitGraph
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The selected graph and its inverse in the native models

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.UnitCounitGraphTests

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

open CartesianMonoidalCategory (lift fst snd)

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "W" => (eligibleCounitRepresentatives f g : SSet)

theorem inverse (s : U ⟶ obj f g) (hs : s ≫ unit f g = 𝟙 _)
    (t : W ⟶ obj f g) (ht : t ≫ toCounit f g = 𝟙 _) :
    HasSimplicialHomotopyInverse (t ≫ unit f g) ∧
    Nonempty (SSet.Homotopy ((s ≫ toCounit f g) ≫ t ≫ unit f g) (𝟙 U)) := by
  obtain ⟨a, b⟩ := section_round_trips f g s t hs ht
  exact ⟨⟨s ≫ toCounit f g, b, a⟩, a⟩

theorem css :
    let k := imageArrow E f
    let l := imageArrow E g
    ∃ s : (eligibleUnitRepresentatives k l : SSet) ⟶ obj k l,
      s ≫ unit k l = 𝟙 _ ∧ HasSimplicialHomotopyInverse s ∧
      HasSimplicialHomotopyInverse (s ≫ toCounit k l) := by
  intro k l
  obtain ⟨a, s, c, i, j, _⟩ := exists_graph_equivalence k l
  have u := congrArg (· ≫ fst _ _) c
  have w := congrArg (· ≫ snd _ _) c
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd] at u w
  exact ⟨s, u, i, w.symm ▸ j⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (a : (eligibleUnitRepresentatives i i : SSet) ⟶
        (eligibleCounitRepresentatives i i : SSet))
      (x : π₀ (eligibleUnitRepresentatives i i : SSet)),
      HasSimplicialHomotopyInverse a ∧
      (eligibleCounitComponentsEquiv i i (mapπ₀ a x)).val =
        (Bicategory.Adjunction.id (of A)).counit := by
  let d := Bicategory.Adjunction.id (of A)
  obtain ⟨x, hx⟩ := (eligibleUnitComponentsEquiv i i).surjective ⟨d.unit, d, rfl⟩
  obtain ⟨y, hy⟩ := (eligibleCounitComponentsEquiv i i).surjective ⟨d.counit, d, rfl⟩
  obtain ⟨a, _, _, _, e, h⟩ := exists_graph_equivalence i i
  refine ⟨a, x, e, ?_⟩
  rw [(h x y).mpr ⟨d, (congrArg Subtype.val hx).symm, (congrArg Subtype.val hy).symm⟩, hy]

end

end LeanFormalizations.UnitCounitGraphTests
