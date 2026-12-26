module

import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Tests for the first two tetrahedra

Use the actual coherent nerve on the endomorphism quasicategory with the
two prescribed horns. On the walking arrow, realize an actual joint choice.
-/

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.AdjunctionTetrahedraTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

theorem nerveComparison {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
    (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    HasSimplicialHomotopyInverse
      (JointTetrahedron.jointMap (omega f g η ε α) (tau f g η ε β) (E.map Y Y)) :=
  compare_tetrahedra f g η ε α β _
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y)

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (r : RightFiller i i (Identity.unit A) (Identity.counit A))
      (l : LeftFiller i i (Identity.unit A) (Identity.counit A)),
      Nonempty ((tetrahedra i i (Identity.unit A) (Identity.counit A) r l) _⦋0⦌) ∧
      HasSimplicialHomotopyInverse (JointTetrahedron.jointMap
        (omega i i (Identity.unit A) (Identity.counit A) r)
        (tau i i (Identity.unit A) (Identity.counit A) l) (E.map A A)) := by
  obtain ⟨r, l, _, _, h⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨r, l, h, nerveComparison i i _ _ r l⟩

end

end LeanFormalizations.AdjunctionTetrahedraTests
