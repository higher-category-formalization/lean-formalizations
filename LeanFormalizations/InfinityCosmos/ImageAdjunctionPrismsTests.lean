module

import LeanFormalizations.InfinityCosmos.ImageAdjunctionPrisms
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra

/-!
# The image of both adjunction prisms along the coherent nerve

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.ImageAdjunctionPrismsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open AdjunctionPrisms TrianglePrism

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
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E
local notation "α'" => imageRight f g η ε α E
local notation "β'" => imageLeft f g η ε β E

local notation "L" => AdjunctionPrisms.image f g η ε α β E

theorem coherentNerve : HasSimplicialHomotopyInverse L :=
  image_equivalence f g η ε α β E
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y)

theorem naturality :
    inclusion f g η ε α β ≫ L =
      imageTetrahedraMap f g η ε α β E ≫ inclusion Ff Fg η' ε' α' β' :=
  inclusion_image f g η ε α β E

theorem diagrams {K : SSet.{0}} (z : K ⟶ space f g η ε α β) :
    Gamma.family (SSet.yonedaEquiv.symm (Edge.CompStruct.simplex α'))
      (gamma Ff Fg η' ε' α' β' (z ≫ L)) =
        Gamma.family (SSet.yonedaEquiv.symm α.simplex) (gamma f g η ε α β z) ≫ E.map Y X ∧
    family Ff Fg η' ε' α' β' (z ≫ L) = family f g η ε α β z ≫ E.map Y Y :=
  image_diagrams f g η ε α β E z

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (a : RightFiller i i (Identity.unit A) (Identity.counit A))
      (b : LeftFiller i i (Identity.unit A) (Identity.counit A)),
      Nonempty (Δ[1] ⟶ space i i (Identity.unit A) (Identity.counit A) a b) ∧
      HasSimplicialHomotopyInverse
        (AdjunctionPrisms.image i i (Identity.unit A) (Identity.counit A) a b E) := by
  obtain ⟨a, b, _, _, ⟨x⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨a, b, ⟨SSet.const x ≫ inclusion i i _ _ a b⟩, coherentNerve i i _ _ a b⟩

end

end LeanFormalizations.ImageAdjunctionPrismsTests
