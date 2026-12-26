module

import LeanFormalizations.InfinityCosmos.OppositeAdjunctionFamilies
import LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra

/-!
# Opposite adjunction data and the coherent nerve

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.OppositeAdjunctionFamiliesTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories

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


local notation "A₁" => rightFillerOpposite f g η ε α
local notation "B₁" => leftFillerOpposite f g η ε β

/-- Specialize both diagram equations to the actual enriched coherent nerve. -/
theorem coherentNerve {K : SSet.{0}} (a : K ⟶ tetrahedra f g η ε α β) :
    type_of% (opposite_image f g η ε α β E a) :=
  opposite_image f g η ε α β E a

theorem nerveComparison :
    HasSimplicialHomotopyInverse (imageTetrahedraMap f g η ε α β E) :=
  hasSimplicialHomotopyInverse_imageTetrahedraMap f g η ε α β E
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y)

theorem triangleFamilies {K : SSet.{0}} (x : K ⟶ leftSpace f g η ε) (y : K ⟶ rightSpace f g η ε) :
    (x ≫ (leftOpposite f g η ε).hom) ≫ rightDiagram (opOneCell g) (opOneCell f) η ε =
      x ≫ leftDiagram f g η ε ∧
    (y ≫ (rightOpposite f g η ε).hom) ≫ leftDiagram (opOneCell g) (opOneCell f) η ε =
      y ≫ rightDiagram f g η ε := by
  constructor
  · rw [Category.assoc, leftOpposite_diagram f g η ε]
  · rw [Category.assoc, rightOpposite_diagram f g η ε]

include α β in
theorem transposeAtLeft :
    ∃ m : Transpose.UnitChoice (opOneCell g) (opOneCell f) η,
      HasSimplicialHomotopyInverse m.map := by
  let : Quasicategory (sHom (Opposite.op Y) (Opposite.op X)) := source X Y
  let : Quasicategory (sHom (Opposite.op Y) (Opposite.op Y)) := source Y Y
  obtain ⟨m, n⟩ := Transpose.choices (opOneCell g) (opOneCell f) η ε
  exact ⟨m, (Transpose.transpose_inverse B₁ A₁ m n).1⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (a : RightFiller i i (Identity.unit A) (Identity.counit A))
      (b : LeftFiller i i (Identity.unit A) (Identity.counit A)),
      Nonempty (Δ[1] ⟶ tetrahedra (opOneCell i) (opOneCell i) (Identity.unit A) (Identity.counit A)
        (leftFillerOpposite i i _ _ b) (rightFillerOpposite i i _ _ a)) := by
  obtain ⟨a, b, _, _, ⟨x⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨a, b, ⟨SSet.const x ≫ (oppositeTetrahedra i i _ _ a b).hom⟩⟩

end

end LeanFormalizations.OppositeAdjunctionFamiliesTests
