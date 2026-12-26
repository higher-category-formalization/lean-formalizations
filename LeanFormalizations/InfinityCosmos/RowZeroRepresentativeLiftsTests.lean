module

import LeanFormalizations.InfinityCosmos.RowZeroRepresentativeLifts
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Test row zero at moving images, higher paths with prescribed endpoints
and the identity adjunction of the coherent nerve of the walking arrow.
The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MorphismProperty
open scoped Simplicial

universe v

namespace LeanFormalizations.RowZeroRepresentativeLiftsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance source (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance target (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

variable {X Y : CompleteSegalSpace.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "u" => eligibleUnitRepresentativesMap E f g (e X X) (e X Y) (e Y X) (e Y Y)
local notation "c" => eligibleCounitRepresentativesMap E f g (e X X) (e X Y) (e Y X) (e Y Y)
local notation "r" => jointAdjunctionRepresentativesMap f g E (e X X) (e X Y) (e Y X) (e Y Y)
local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "J" => (jointAdjunctionRepresentatives f g : SSet)
local notation "J'" => (jointAdjunctionRepresentatives Ff Fg : SSet)

theorem strictPaths :
    (∀ x y, (monomorphisms SSet).rlp (cylinderMappingFiberMap u x y)) ∧
    (∀ x y, (monomorphisms SSet).rlp (cylinderMappingFiberMap c x y)) ∧
    (∀ x y, (monomorphisms SSet).rlp (cylinderMappingFiberMap r x y)) := by
  obtain ⟨hu, hc, hr⟩ := rowZero_representative_lifts f g
  exact ⟨fun x y ↦ rlp_cylinderMappingFiberMap x y hu,
    fun x y ↦ rlp_cylinderMappingFiberMap x y hc, fun x y ↦ rlp_cylinderMappingFiberMap x y hr⟩

theorem boundary (a : (∂Δ[2] : SSet) ⟶ J) (b : Δ[2] ⟶ J') (h : a ≫ r = (SSet.boundary 2).ι ≫ b) :
    ∃ z : Δ[2] ⟶ J, (SSet.boundary 2).ι ≫ z = a ∧ z ≫ r = b ∧
      (cylinderMappingFiberHomEquiv _ _ (z ≫ Varying.unit f g)).val ≫ (E).map X X =
        (cylinderMappingFiberHomEquiv _ _ (b ≫ Varying.unit Ff Fg)).val ∧
      (cylinderMappingFiberHomEquiv _ _ (z ≫ Varying.counit f g)).val ≫ (E).map Y Y =
        (cylinderMappingFiberHomEquiv _ _ (b ≫ Varying.counit Ff Fg)).val :=
  lift_rowZero_joint_family f g (SSet.boundary 2).ι a b h

private abbrev A := coherentNerveOnQCat.obj (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0})
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ x : (jointAdjunctionRepresentatives i i : SSet) _⦋0⦌,
      jointAdjunctionComponentsEquiv i i (π₀.mk x) = Bicategory.Adjunction.id (of A) ∧
      (monomorphisms SSet).rlp (cylinderMappingFiberMap
        (jointAdjunctionRepresentativesMap i i E (e A A) (e A A) (e A A) (e A A)) x x) := by
  let t := jointAdjunctionComponentsEquiv i i
  obtain ⟨z, hz⟩ := π₀.mk_surjective (t.symm (Bicategory.Adjunction.id (of A)))
  exact ⟨z, by rw [hz]; exact t.apply_symm_apply _, (strictPaths i i).2.2 z z⟩

end

end LeanFormalizations.RowZeroRepresentativeLiftsTests
