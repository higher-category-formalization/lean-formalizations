module

import LeanFormalizations.InfinityCosmos.VaryingUnitChoices
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Relative extension over varying units and a marked section

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.VaryingUnitChoicesTests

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

theorem relative {T S : SSet.{0}} (j : T ⟶ S) [Mono j]
    (a : T ⟶ obj f g) (u : S ⟶ (eligibleUnitRepresentatives f g : SSet))
    (h : a ≫ unit f g = j ≫ u) :
    ∃ (b : S ⟶ obj f g) (c : S ⟶ (eligibleCounitRepresentatives f g : SSet)),
      j ≫ b = a ∧ b ≫ unit f g = u ∧
      c ≫ (eligibleCounitRepresentatives f g).ι = b ≫ counit f g ∧
      j ≫ c ≫ (eligibleCounitRepresentatives f g).ι = a ≫ counit f g ∧
      j ≫ b ≫ triangle f g = a ≫ triangle f g := by
  have := trivial_unit f g j (monomorphisms.infer_property j)
  have sq : CommSq a j (unit f g) u := ⟨h⟩
  obtain ⟨l, hl⟩ := eligible_counit f g
  exact ⟨sq.lift, sq.lift ≫ l, sq.fac_left, sq.fac_right, by rw [Category.assoc, hl],
    by rw [Category.assoc, hl, ← Category.assoc, sq.fac_left],
    by rw [← Category.assoc, sq.fac_left]⟩

/-- Extend a specific point in a strict fiber to a section over all eligible units. -/
theorem marked (z : Δ[0] ⟶ (eligibleUnitRepresentatives f g : SSet))
    (p : Δ[0] ⟶ CounitChoices.obj f g (edge f g z)) :
    ∃ s : (eligibleUnitRepresentatives f g : SSet) ⟶ obj f g, s ≫ unit f g = 𝟙 _ ∧
      z ≫ s ≫ counit f g = p ≫ CounitChoices.counit f g (edge f g z) ∧
      z ≫ s ≫ triangle f g = p ≫ CounitChoices.triangle f g (edge f g z) := by
  have : Mono z := mono_of_mono_fac (show z ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _
    from stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨k, h, c, d⟩ := fiber f g z
  obtain ⟨s, _, e, t, _⟩ := relative f g z (p ≫ k) (𝟙 _) (by
    rw [Category.assoc, h.w, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (p ≫ _) (𝟙 _), Category.id_comp, Category.comp_id])
  exact ⟨s, t, by rw [← Category.assoc, e, Category.assoc, c],
    by rw [← Category.assoc, e, Category.assoc, d]⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

/-- Test the projection in each native model. -/
theorem walkingArrow :
    Nonempty ((eligibleUnitRepresentatives i i : SSet) _⦋0⦌) ∧
    (monomorphisms SSet).rlp (unit i i) ∧
    (monomorphisms SSet).rlp (unit (imageArrow E i) (imageArrow E i)) := by
  obtain ⟨a, b, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨adj, hu, _⟩ := (exists_adjunction_iff i i _ _).mpr ⟨b, a⟩
  exact ⟨⟨⟨_, (mem_eligibleUnitRepresentatives_iff i i _).mpr ⟨adj, hu⟩⟩⟩,
    trivial_unit i i, trivial_unit _ _⟩

end

end LeanFormalizations.VaryingUnitChoicesTests
