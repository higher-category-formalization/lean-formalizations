module

import LeanFormalizations.InfinityCosmos.OppositeFiniteStage
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Test reversal of the varying family in the native
models. The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.OppositeFiniteStageTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open FiniteStage

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

local instance sourceOp (U V : QCat.{0}) :
    (sHom (Opposite.op U) (Opposite.op V)).Quasicategory := source V U

local instance targetOp (U V : CompleteSegalSpace.{0}) :
    (sHom (Opposite.op U) (Opposite.op V)).Quasicategory := target V U

local notation "V" => SimplicialCategory.homEquiv'

variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E
local notation "N" => FiniteStage.image f g η ε E

local notation "F" => opOneCell g
local notation "G" => opOneCell f

theorem diagrams {K : SSet.{0}} (a : K ⟶ spaceOverTriangles f g η ε) :
    (a ≫ (oppositeIso f g η ε).hom) ≫ firstDiagram F G η ε =
      a ≫ secondDiagram f g η ε ∧
    (a ≫ (oppositeIso f g η ε).hom) ≫ secondDiagram F G η ε =
      a ≫ firstDiagram f g η ε := by
  exact ⟨(Category.assoc _ _ _).trans (congrArg (a ≫ ·) (opposite_first f g η ε)),
    (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (opposite_second f g η ε))⟩

theorem coherentNerve {K : SSet.{0}} (a : K ⟶ spaceOverTriangles f g η ε) :
    ((a ≫ N) ≫ (oppositeIso Ff Fg η' ε').hom) ≫
      firstDiagram (opOneCell Fg) (opOneCell Ff) η' ε' =
        a ≫ secondDiagram f g η ε ≫ extensionCorePostcomp Δ[3] (E.map Y Y) := by
  rw [Category.assoc (a ≫ N), opposite_first, Category.assoc a]
  exact congrArg (a ≫ ·) (image_second f g η ε E)

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    Nonempty (Δ[1] ⟶ spaceOverTriangles (opOneCell i) (opOneCell i)
      (Identity.unit A) (Identity.counit A)) := by
  obtain ⟨α, β, _, _, ⟨z⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨SSet.const z ≫ (fiber i i _ _ α β).choose ≫
    (oppositeIso i i (Identity.unit A) (Identity.counit A)).hom⟩

end

end LeanFormalizations.OppositeFiniteStageTests
