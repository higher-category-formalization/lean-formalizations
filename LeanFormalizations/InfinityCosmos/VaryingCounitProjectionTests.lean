module

import LeanFormalizations.InfinityCosmos.VaryingCounitProjection
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Relative extension over eligible counits

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.VaryingCounitProjectionTests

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
    (a : T ⟶ obj f g) (c : S ⟶ (eligibleCounitRepresentatives f g : SSet))
    (h : a ≫ counit f g = j ≫ c ≫ (eligibleCounitRepresentatives f g).ι) :
    ∃ b : S ⟶ obj f g, j ≫ b = a ∧ b ≫ toCounit f g = c ∧
      j ≫ b ≫ unit f g = a ≫ unit f g ∧
      j ≫ b ≫ triangle f g = a ≫ triangle f g := by
  have := trivial_toCounit f g j (monomorphisms.infer_property j)
  have sq : CommSq a j (toCounit f g) c := ⟨by
    rw [← cancel_mono (eligibleCounitRepresentatives f g).ι, Category.assoc, toCounit_ι,
      Category.assoc, h]⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right, by rw [← Category.assoc, sq.fac_left],
    by rw [← Category.assoc, sq.fac_left]⟩

/-- Prescribe an entire triangle at one vertex of the counit space. -/
theorem marked (z : Δ[0] ⟶ (eligibleCounitRepresentatives f g : SSet))
    (p : Δ[0] ⟶ FixedCounitFiber.obj f g (counitEdge f g z)) :
    ∃ s : (eligibleCounitRepresentatives f g : SSet) ⟶ obj f g, s ≫ toCounit f g = 𝟙 _ ∧
      z ≫ s ≫ unit f g ≫ (eligibleUnitRepresentatives f g).ι =
        p ≫ FixedCounitFiber.unit f g (counitEdge f g z) ∧
      z ≫ s ≫ triangle f g = p ≫ FixedCounitFiber.triangle f g (counitEdge f g z) := by
  have : Mono z := mono_of_mono_fac (show z ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _
    from stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨k, h, c, d⟩ := counitFiber f g z
  obtain ⟨s, e, t, _⟩ := relative f g z (p ≫ k) (𝟙 _) (by
    rw [← toCounit_ι, ← Category.assoc, Category.assoc p k, h.w,
      ← Category.assoc p, stdSimplex.isTerminalObj₀.hom_ext (p ≫ _) (𝟙 _),
      Category.id_comp, Category.id_comp])
  exact ⟨s, t, by rw [← Category.assoc, e, Category.assoc, c],
    by rw [← Category.assoc, e, Category.assoc, d]⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

/-- Nonempty base, and both legs of the span in each native model. -/
theorem walkingArrow :
    Nonempty ((eligibleCounitRepresentatives i i : SSet) _⦋0⦌) ∧
    (monomorphisms SSet).rlp (unit i i) ∧
    (monomorphisms SSet).rlp (toCounit i i) ∧
    (monomorphisms SSet).rlp (unit (imageArrow E i) (imageArrow E i)) ∧
    (monomorphisms SSet).rlp (toCounit (imageArrow E i) (imageArrow E i)) := by
  obtain ⟨a, b, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨adj, _, hc⟩ := (exists_adjunction_iff i i _ _).mpr ⟨b, a⟩
  exact ⟨⟨⟨_, (mem_eligibleCounitRepresentatives_iff i i _).mpr ⟨adj, hc⟩⟩⟩,
    trivial_unit i i, trivial_toCounit i i, trivial_unit _ _, trivial_toCounit _ _⟩

end

end LeanFormalizations.VaryingCounitProjectionTests
