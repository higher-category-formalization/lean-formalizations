module

import LeanFormalizations.InfinityCosmos.EligibleRepresentativePaths
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Paths of eligible representatives under the coherent nerve

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

namespace LeanFormalizations.EligibleRepresentativePathsTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces Quasicategories ContractibleLegPaths
open HomotopicalAlgebra MorphismProperty Limits
open scoped SSet.modelCategoryQuillen

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V


variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

private theorem loc (U V : QCat.{0}) : categoricalEquivalences (E.map U V) :=
  coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence U V

local notation "k" => eligibleUnitRepresentativesMap E f g (loc X X) (loc X Y) (loc Y X) (loc Y Y)
local notation "l" => eligibleCounitRepresentativesMap E f g (loc X X) (loc X Y) (loc Y X) (loc Y Y)
local notation "m" => jointAdjunctionRepresentativesMap f g E (loc X X) (loc X Y) (loc Y X) (loc Y Y)

theorem images :
    (∀ x y, HasSimplicialHomotopyInverse (cylinderMappingFiberMap k x y)) ∧
    (∀ x y, HasSimplicialHomotopyInverse (cylinderMappingFiberMap l x y)) ∧
    (∀ x y, HasSimplicialHomotopyInverse (cylinderMappingFiberMap m x y)) :=
  compareRepresentativePaths f g E (loc X X) (loc X Y) (loc Y X) (loc Y Y)

theorem jointPaths {T : SSet.{0}} (x y : (jointAdjunctionRepresentatives f g : SSet) _⦋0⦌)
    (d : T ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv _ _ (d ≫ cylinderMappingFiberMap m x y)).val ≫
        (jointAdjunctionRepresentatives _ _).ι =
      (cylinderMappingFiberHomEquiv _ _ d).val ≫ (jointAdjunctionRepresentatives f g).ι ≫
        (k ⊗ₘ l) := by
  rw [cylinderMappingFiberMap_homEquiv, Category.assoc, jointAdjunctionRepresentativesMap_ι]

theorem inside (a b : (eligibleUnitRepresentatives f g : SSet) _⦋0⦌)
    (c d : (eligibleCounitRepresentatives f g : SSet) _⦋0⦌) :
    IsIso (cylinderMappingFiberMap (eligibleUnitRepresentatives f g).ι a b) ∧
    IsIso (cylinderMappingFiberMap (eligibleCounitRepresentatives f g).ι c d) :=
  ⟨eligibleUnitPaths f g a b, eligibleCounitPaths f g c d⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
local notation "U" => (eligibleUnitRepresentatives i i : SSet)
local notation "W" => (eligibleCounitRepresentatives i i : SSet)

theorem walkingArrow :
    ∃ x : (jointAdjunctionRepresentatives i i : SSet) _⦋0⦌,
      jointAdjunctionComponentsEquiv i i (π₀.mk x) = Bicategory.Adjunction.id (of A) ∧
      IsIso (cylinderMappingFiberMap (jointAdjunctionRepresentatives i i).ι x x ≫
        CartesianMonoidalCategory.lift (cylinderMappingFiberMap (fst U W) x.val x.val)
          (cylinderMappingFiberMap (snd U W) x.val x.val)) := by
  let e := jointAdjunctionComponentsEquiv i i
  obtain ⟨z, hz⟩ := π₀.mk_surjective (e.symm (Bicategory.Adjunction.id (of A)))
  exact ⟨z, by rw [hz]; exact e.apply_symm_apply _, jointRepresentativePaths i i z z⟩

local notation "C" => (eligibleCounitRepresentatives f g : SSet)

theorem strictFiber {B D : SSet.{0}} (p : B ⟶ counitMappingFiber f g) [Fibration p]
    (a : B _⦋0⦌) (x y : C _⦋0⦌) (h : p.app _ a = x.val)
    (ha : HasSimplicialHomotopyInverse (terminal.from B))
    (u : D ⟶ B) (s : IsPullback u (stdSimplex.isTerminalObj₀.from _) p (pt y.val)) :
    ∃ (e : PathsToFiber.obj p y.val a ⟶ D)
      (r : PathsToFiber.obj p y.val a ⟶ cylinderMappingFiber x y),
      HasSimplicialHomotopyInverse e ∧ (monomorphisms SSet).rlp r ∧
      e ≫ u = PathsToFiber.path p y.val a ≫ fixedSourceArrowsTarget a := by
  let : (counitMappingFiber f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  let := eligibleCounitRepresentatives_fibration f g
  obtain ⟨e, r, he, hr, w, _⟩ :=
    fiber_selected_paths (eligibleCounitRepresentatives f g).ι p a x y h ha u s
  exact ⟨e, r, he, hr, w⟩

end

end LeanFormalizations.EligibleRepresentativePathsTests
