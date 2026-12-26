module

import LeanFormalizations.InfinityCosmos.MovingJointLifts
import LeanFormalizations.CompleteSegalSpaces.RowZeroLocalEquivalence
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra

/-!
# Row-zero lifts with prescribed images and a fixed subfamily

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
The [inner horn inclusion lemma](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/InnerFibration.lean)
is by Jack McKoen (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.MovingJointLiftsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories CompleteSegalSpaces
open FiniteStage

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance source (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance target (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "V" => SimplicialCategory.homEquiv'

variable {X Y : CompleteSegalSpace.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E

local notation "N" => FiniteStage.image f g η ε E
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "S" => spaceOverTriangles f g η ε
local notation "S'" => spaceOverTriangles Ff Fg η' ε'

private theorem localIso (A B : CompleteSegalSpace.{v}) :
    quasicategoryIsofibrations ((E).map A B) := by
  have h := rlp_monomorphisms_rowZeroNative_hom A B
  exact (quasicategoryIsofibrations_iff _).2
    ⟨⟨fun _ _ j hj ↦ h j (innerHornInclusions_le_monomorphisms j hj)⟩,
      h _ (stdSimplex.isTerminalObj₀.mono_from _)⟩

theorem rowZero : Fibration N ∧ (monomorphisms SSet).rlp N :=
  ⟨fibration_image f g η ε E (localIso X Y) (localIso Y X) (localIso Y Y),
    rlp_image f g η ε E (localIso X Y) (localIso Y X) (localIso Y Y)
      (e X Y) (e Y X) (e Y Y)⟩

theorem relative {K L : SSet.{v}} (j : K ⟶ L) [Mono j] (a : K ⟶ S) (w : L ⟶ S')
    (h : a ≫ N = j ≫ w) :
    ∃ z : L ⟶ S, j ≫ z = a ∧ z ≫ N = w ∧
      z ≫ projection f g η ε ≫ (leftMap f g η ε E ⊗ₘ rightMap f g η ε E) =
        w ≫ projection Ff Fg η' ε' ∧
      z ≫ firstDiagram f g η ε ≫ extensionCorePostcomp Δ[3] ((E).map Y Y) =
        w ≫ firstDiagram Ff Fg η' ε' ∧
      z ≫ secondDiagram f g η ε ≫ extensionCorePostcomp Δ[3] ((E).map Y Y) =
        w ≫ secondDiagram Ff Fg η' ε' := by
  have := (rowZero f g η ε).2 j inferInstance
  have sq : CommSq a j N w := ⟨h⟩
  refine ⟨sq.lift, sq.fac_left, sq.fac_right, ?_, ?_, ?_⟩
  · rw [← image_projection, ← Category.assoc, sq.fac_right]
  · rw [← image_first, ← Category.assoc, sq.fac_right]
  · rw [← image_second, ← Category.assoc, sq.fac_right]

theorem prescribed {K : SSet.{v}} (w : K ⟶ S') :
    (monomorphisms SSet).rlp (Limits.pullback.snd N w) :=
  (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (rowZero f g η ε).2

private abbrev A := coherentNerveOnQCat.obj (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0})
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    Nonempty (Δ[1] ⟶ spaceOverTriangles i i (Identity.unit A) (Identity.counit A)) ∧
    IsSplitEpi (FiniteStage.image i i (Identity.unit A) (Identity.counit A) E) := by
  obtain ⟨x, y, _, _, ⟨z⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms
    (rowZero i i (Identity.unit A) (Identity.counit A)).2
  exact ⟨⟨SSet.const z ≫ (fiber i i _ _ x y).choose⟩, IsSplitEpi.mk' ⟨s, hs⟩⟩

end

end LeanFormalizations.MovingJointLiftsTests
