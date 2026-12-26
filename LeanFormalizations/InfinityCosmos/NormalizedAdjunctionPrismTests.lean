module

import LeanFormalizations.InfinityCosmos.NormalizedAdjunctionPrism
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra

/-!
# Gluing tests and a check against exchanging the middle and last cells

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.NormalizedAdjunctionPrismTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open Normalized TrianglePrism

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

theorem coherentNerve {K : SSet.{0}} (a : K ⟶ tetrahedra f g η ε α β) :
    HasSimplicialHomotopyInverse (imageTetrahedraMap f g η ε α β E) ∧
    Boundary Ff Fg η' ε' α' β' (assemble f g η ε α β a ≫ E.map Y Y) := by
  refine ⟨hasSimplicialHomotopyInverse_imageTetrahedraMap f g η ε α β E
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y), ?_⟩
  rw [← assemble_image f g η ε α β E a]
  exact assemble_boundary Ff Fg η' ε' α' β' _

theorem noExchange :
    ¬ ∃ D : prism.{0} ⟶ prism, cell 0 ≫ D = cell 0 ∧ cell 1 ≫ D = cell 2 := by
  rintro ⟨D, d₀, d₁⟩
  have h := congrArg (· ≫ D) first_overlap.{0}
  rw [Category.assoc, Category.assoc, d₀, d₁] at h
  have e := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) h
  exact (by decide : stdSimplex.δ 1 ≫ cell.{0} 0 ≫ CartesianMonoidalCategory.snd _ _ ≠
    stdSimplex.δ 1 ≫ cell 2 ≫ CartesianMonoidalCategory.snd _ _)
    (by simpa only [Category.assoc] using e)

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (a : RightFiller i i (Identity.unit A) (Identity.counit A))
      (b : LeftFiller i i (Identity.unit A) (Identity.counit A)),
      Nonempty (Prisms i i (Identity.unit A) (Identity.counit A) a b Δ[1]) := by
  obtain ⟨a, b, _, _, ⟨x⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨a, b, ⟨(prismEquiv i i _ _ a b Δ[1]).symm (SSet.const x)⟩⟩

end

end LeanFormalizations.NormalizedAdjunctionPrismTests
