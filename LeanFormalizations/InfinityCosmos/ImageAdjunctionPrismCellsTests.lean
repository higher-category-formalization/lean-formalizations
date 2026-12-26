module

import LeanFormalizations.InfinityCosmos.ImageAdjunctionPrismCells
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

/-!
# The coherent nerve on all varying prism cells up to the common triangle
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.ImageAdjunctionPrismCellsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open ImagePrismCells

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
  (α : RightFiller f g η ε)

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E
local notation "α'" => imageRight f g η ε α E

local notation "M" => gammaMap f g η ε α E
local notation "N" => firstMap f g η ε α E
local notation "L" => middleMap f g η ε α E

theorem comparisons :
    HasSimplicialHomotopyInverse M ∧ HasSimplicialHomotopyInverse N ∧
      HasSimplicialHomotopyInverse L :=
  ⟨gamma_equivalence f g η ε α E, first_equivalence f g η ε α E,
    middle_equivalence f g η ε α E⟩

theorem forget :
    L ≫ MiddleDeltaCell.projection Ff Fg η' ε' α' ≫ FirstDeltaCell.projection Ff Fg η' ε' α' =
      MiddleDeltaCell.projection f g η ε α ≫ FirstDeltaCell.projection f g η ε α ≫ M := by
  rw [← Category.assoc, (middle_spec f g η ε α E).1, Category.assoc _ N,
    (first_spec f g η ε α E).1]

theorem prescribed (K : SSet.{0}) :
    FirstDeltaCell.center f g η ε α K ≫ N = FirstDeltaCell.center Ff Fg η' ε' α' K :=
  first_center f g η ε α E K

theorem common {K : SSet.{0}} (z : K ⟶ MiddleDeltaCell.space f g η ε α) :
    stdSimplex.δ 2 ▷ K ≫ MiddleDeltaCell.family Ff Fg η' ε' α' (z ≫ L) =
      (stdSimplex.δ 2 ▷ K ≫ MiddleDeltaCell.family f g η ε α z) ≫ E.map Y Y :=
  common_triangle f g η ε α E z

end

end LeanFormalizations.ImageAdjunctionPrismCellsTests
