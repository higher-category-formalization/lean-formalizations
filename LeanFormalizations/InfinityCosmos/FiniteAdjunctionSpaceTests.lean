module

import LeanFormalizations.InfinityCosmos.FiniteAdjunctionSpace
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Test the comparison and the map on the prescribed fibers in the native
models. The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.FiniteAdjunctionSpaceTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open FiniteStage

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
local notation "N" => FiniteStage.image f g η ε E

theorem coherentNerve :
    Fibration (projection f g η ε) ∧ Fibration (projection Ff Fg η' ε') ∧
    HasSimplicialHomotopyInverse N ∧
    N ≫ projection Ff Fg η' ε' =
      projection f g η ε ≫ (leftMap f g η ε E ⊗ₘ rightMap f g η ε E) :=
  ⟨fibration f g η ε, fibration Ff Fg η' ε',
    image_inverse f g η ε E
      (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence X Y)
      (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y X)
      (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y),
    image_projection f g η ε E⟩

theorem prescribed (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    {K : SSet.{0}} (a : K ⟶ tetrahedra f g η ε α β) :
    a ≫ (fiber f g η ε α β).choose ≫ N = a ≫ imageTetrahedraMap f g η ε α β E ≫
      (fiber Ff Fg η' ε' (imageRight f g η ε α E) (imageLeft f g η ε β E)).choose :=
  congrArg (a ≫ ·) (fiber_image f g η ε E α β)

theorem diagrams {K : SSet.{0}} (a : K ⟶ spaceOverTriangles f g η ε) :
    (a ≫ N) ≫ firstDiagram Ff Fg η' ε' =
      a ≫ firstDiagram f g η ε ≫ extensionCorePostcomp Δ[3] (E.map Y Y) ∧
    (a ≫ N) ≫ secondDiagram Ff Fg η' ε' =
      a ≫ secondDiagram f g η ε ≫ extensionCorePostcomp Δ[3] (E.map Y Y) := by
  constructor
  · exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (image_first f g η ε E))
  · exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (image_second f g η ε E))

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    Nonempty (Δ[1] ⟶ spaceOverTriangles i i (Identity.unit A) (Identity.counit A)) := by
  obtain ⟨α, β, _, _, ⟨z⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨SSet.const z ≫ (fiber i i _ _ α β).choose⟩

end

end LeanFormalizations.FiniteAdjunctionSpaceTests
