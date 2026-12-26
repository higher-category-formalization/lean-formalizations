module

import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.InfinityCosmos.CounitPairEquivalence
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Checks for the q endpoint at the actual counit

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.CounitPairEquivalenceTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories
open Pairs PrescribedTriangle

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
    [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

local notation "N" => AtCounit.toPairs f g η ε

theorem arbitrary {T : SSet.{v}} (z : T ⟶ rightSpace f g η ε) :
    (families f g η ε ε T (z ≫ N)).val =
      (uncurry (z ≫ rightDiagram f g η ε ≫ underlying Δ[2] (sHom Y X)),
       CartesianMonoidalCategory.fst _ _ ≫
         SSet.yonedaEquiv.symm (Edge.CompStruct.idComp ε).simplex) := by
  obtain ⟨a, b⟩ := AtCounit.diagrams f g η ε z
  exact (families_val f g η ε ε _).trans (Prod.ext a b)

theorem higher (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    (x y : (rightSpace f g η ε) _⦋0⦌) :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap N x y) := by
  let := kanComplex_rightSpace f g η ε
  let := kan_pairs f g η ε ε
  exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap _
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr
      (AtCounit.equivalence f g η ε α β)) x y

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    Nonempty (Δ[1] ⟶ pairs i i (Identity.unit A) (Identity.counit A) (Identity.counit A)) ∧
    HasSimplicialHomotopyInverse (AtCounit.toPairs i i (Identity.unit A) (Identity.counit A)) := by
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨⟨SSet.const (rightVertexEquiv i i _ _ α) ≫ AtCounit.toPairs i i _ _⟩,
    AtCounit.equivalence i i _ _ α β⟩

end

end LeanFormalizations.CounitPairEquivalenceTests
