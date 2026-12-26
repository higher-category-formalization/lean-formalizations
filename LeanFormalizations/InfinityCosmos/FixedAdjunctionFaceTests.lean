module

import LeanFormalizations.InfinityCosmos.FixedAdjunctionFace
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Fixing a face and taking the homotopy fiber of its inclusion

Test both comparisons on the coherent nerve and an actual identity adjunction.
The last test uses an identity fibration with no path to the specified point.

The [nerve edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L186)
are by Joël Riou (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

namespace LeanFormalizations.FixedAdjunctionFaceTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

open JointTetrahedron PrescribedTriangle

theorem nerveComparison {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
    (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    (μ : (middle (rim (doubleWhisker f g η) (counitDiagonal f g ε) ε)) _⦋0⦌)
    (z : (tetrahedra f g η ε α β) _⦋0⦌) :
    let s := omega f g η ε α
    let t := tau f g η ε β
    HasSimplicialHomotopyInverse (postFixed s t μ (E.map Y Y)) ∧
      HasSimplicialHomotopyInverse (postOver s t μ z (E.map Y Y)) :=
  post_inverse _ _ _ _ _ (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y)

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

/-- Take the prescribed face from an actual joint completion. -/
theorem walkingArrow :
    ∃ (r : RightFiller i i (Identity.unit A) (Identity.counit A))
      (l : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (z : (tetrahedra i i (Identity.unit A) (Identity.counit A) r l) _⦋0⦌),
      let s := omega i i (Identity.unit A) (Identity.counit A) r
      let t := tau i i (Identity.unit A) (Identity.counit A) l
      let μ := (common s t).app _ z
      Nonempty ((fixed s t μ) _⦋0⦌) ∧
      Nonempty ((overCompletion s t μ z) _⦋0⦌) ∧
      HasSimplicialHomotopyInverse (postFixed s t μ (E.map A A)) ∧
      HasSimplicialHomotopyInverse (postOver s t μ z (E.map A A)) := by
  obtain ⟨r, l, _, _, ⟨z⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  refine ⟨r, l, z, ?_⟩
  intro s t μ
  refine ⟨?_, (overCompletion_iff s t μ z).mpr rfl, nerveComparison i i _ _ r l μ z⟩
  apply (fixed_iff s t μ ((first s t).app _ z) ((second s t).app _ z)).mpr
  exact ⟨congrArg π₀.mk (ConcreteCategory.congr_hom
    (NatTrans.congr_app (common_first s t).symm _) z), rfl⟩

private abbrev N := nerve (Fin 2)
private abbrev a : N _⦋0⦌ := nerveEquiv.symm 1
private abbrev b : N _⦋0⦌ := nerveEquiv.symm 0

open PathsToFiber in
theorem noPath :
    Nonempty ((fiber (𝟙 N) b) _⦋0⦌) ∧ IsEmpty ((obj (𝟙 N) b a) _⦋0⦌) ∧
      HasSimplicialHomotopyInverse (project (𝟙 N) b a) := by
  refine ⟨⟨SSet.yonedaEquiv (pullback.lift (ContractibleLegPaths.pt b) (𝟙 _) (by simp))⟩,
    ⟨fun x ↦ ?_⟩, inverse_project _ _ _⟩
  have e : N.Edge a b := cylinderMappingFiberVertexEquiv _ _ ((project (𝟙 N) b a).app _ x)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv e))

end

end LeanFormalizations.FixedAdjunctionFaceTests
