module

import LeanFormalizations.InfinityCosmos.AdjunctionHornFamilies
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The coherent nerve on both families over the product of triangle spaces

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open CartesianMonoidalCategory (fst snd tensorHom_fst tensorHom_snd)
open scoped Simplicial

namespace LeanFormalizations.AdjunctionHornFamiliesTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open JointTetrahedron PrescribedTriangle HornFamilies

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

local notation "V" => SimplicialCategory.homEquiv'

variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E
local notation "B" => leftSpace f g η ε ⊗ rightSpace f g η ε
local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε
local notation "M" => leftMap f g η ε E ⊗ₘ rightMap f g η ε E
local notation "O" => snd L R ≫ omegaFamily f g η ε
local notation "T" => fst L R ≫ tauFamily f g η ε

theorem common :
    O ≫ extensionCoreRestriction rimInHorn (sHom Y Y) =
      T ≫ extensionCoreRestriction rimInHorn (sHom Y Y) := by
  rw [Category.assoc, Category.assoc, (omega_spec f g η ε).boundary,
    (tau_spec f g η ε).boundary, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem nerve_pair :
    HasSimplicialHomotopyInverse M ∧
    O ≫ extensionCorePostcomp _ (E.map Y Y) = M ≫ snd _ _ ≫ omegaFamily Ff Fg η' ε' ∧
    T ≫ extensionCorePostcomp _ (E.map Y Y) = M ≫ fst _ _ ≫ tauFamily Ff Fg η' ε' := by
  refine ⟨hasSimplicialHomotopyInverse_pairMap f g η ε E
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence X Y)
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y X), ?_, ?_⟩
  · rw [Category.assoc, omega_natural f g η ε E, ← Category.assoc (M),
      tensorHom_snd, Category.assoc]
  · rw [Category.assoc, tau_natural f g η ε E, ← Category.assoc (M),
      tensorHom_fst, Category.assoc]

theorem prescribed (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    ∃ z : Δ[0] ⟶ B,
      z ≫ O = point _ _ (omega f g η ε α).diagram ∧ z ≫ T = point _ _ (tau f g η ε β).diagram := by
  refine ⟨CartesianMonoidalCategory.lift (SSet.yonedaEquiv.symm (leftVertexEquiv f g η ε β))
    (SSet.yonedaEquiv.symm (rightVertexEquiv f g η ε α)), ?_, ?_⟩
  · rw [CartesianMonoidalCategory.lift_snd_assoc, omega_vertex f g η ε α]
  · rw [CartesianMonoidalCategory.lift_fst_assoc, tau_vertex f g η ε β]

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    Nonempty (Δ[0] ⟶ leftSpace i i (Identity.unit A) (Identity.counit A) ⊗
      rightSpace i i (Identity.unit A) (Identity.counit A)) := by
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨z, _⟩ := prescribed i i _ _ α β
  exact ⟨z⟩

end

end LeanFormalizations.AdjunctionHornFamiliesTests
