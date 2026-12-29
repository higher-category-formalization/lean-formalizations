module

import RiehlVerity.InfinityCosmos.JointFamilyProducts
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Limits SimplicialCategory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe v

namespace LeanFormalizations.JointFamilyProductsTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces FamilyProducts Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev I : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩

theorem diagonal :
    (homProductIso I I I).inv.app _ (homEquiv' I I (𝟙 I), homEquiv' I I (𝟙 I)) =
      homEquiv' I _ (prod.lift (𝟙 I) (𝟙 I)) :=
  vertices_inv I I I _ _

theorem edge (a b : (sHom I I) _⦋1⦌) :
    let p := (homProductIso I I I).inv.app _ (a, b)
    ((eHomWhiskerLeft SSet.{0} I (prod.fst : I ⨯ I ⟶ I)).app _ p,
      (eHomWhiskerLeft SSet.{0} I (prod.snd : I ⨯ I ⟶ I)).app _ p) = (a, b) := by
  have h := (homProductIso I I I).inv_hom_id
  rw [conical] at h
  have hf := congrArg (fun m ↦ m ≫ CartesianMonoidalCategory.fst _ _) h
  have hs := congrArg (fun m ↦ m ≫ CartesianMonoidalCategory.snd _ _) h
  rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp] at hf
  rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp] at hs
  exact Prod.ext (congrArg (fun m ↦ m.app _ (a, b)) hf) (congrArg (fun m ↦ m.app _ (a, b)) hs)


local instance css (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance qcat (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

section

variable {X Y : CompleteSegalSpace.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "res" => jointAdjunctionRepresentativesMap f g E (e _ _) (e _ _) (e _ _) (e _ _)
local notation "k" => eligibleUnitRepresentativesMap E f g (e _ _) (e _ _) (e _ _) (e _ _)
local notation "l" => eligibleCounitRepresentativesMap E f g (e _ _) (e _ _) (e _ _) (e _ _)

theorem rowZero_families (P : SSet.{v}) :
    IsPullback (splitPair f g P) ((ihom P).map res)
      ((ihom P).map k ⊗ₘ (ihom P).map l)
      (splitPair ((mapHom E X Y).obj f) ((mapHom E Y X).obj g) P) ∧
    HasSimplicialHomotopyInverse ((ihom P).map res) :=
  joint_comparison f g E (e _ _) (e _ _) (e _ _) (e _ _) P

end

section

variable {X Y : QCat.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

local notation "E" => coherentNerveNativeEnrichedFunctor
local notation "e" => coherentNerveNative_hom_categoricalEquivalence
local notation "res" => jointAdjunctionRepresentativesMap f g E (e _ _) (e _ _) (e _ _) (e _ _)
local notation "k" => eligibleUnitRepresentativesMap E f g (e _ _) (e _ _) (e _ _) (e _ _)
local notation "l" => eligibleCounitRepresentativesMap E f g (e _ _) (e _ _) (e _ _) (e _ _)

theorem coherentNerve_families (P : SSet.{v}) :
    IsPullback (splitPair f g P) ((ihom P).map res)
      ((ihom P).map k ⊗ₘ (ihom P).map l)
      (splitPair ((mapHom E X Y).obj f) ((mapHom E Y X).obj g) P) ∧
    HasSimplicialHomotopyInverse ((ihom P).map res) :=
  joint_comparison f g E (e _ _) (e _ _) (e _ _) (e _ _) P

end

end

end LeanFormalizations.JointFamilyProductsTests
