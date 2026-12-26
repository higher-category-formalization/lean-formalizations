module

import LeanFormalizations.InfinityCosmos.TransposeTrianglePairs
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Checks at arbitrary k and at the actual counit

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.TransposeTrianglePairsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories
open Pairs PrescribedTriangle

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
    (ε k : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
    [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

theorem reindex {T U : SSet.{v}} (j : U ⟶ T) (z : T ⟶ pairs f g η ε k) :
    (families f g η ε k U (j ≫ z)).val =
      (Δ[2] ◁ j ≫ (families f g η ε k T z).val.1,
       Δ[2] ◁ j ≫ (families f g η ε k T z).val.2) := by
  rw [families_val, families_val]
  simp only [Category.assoc, uncurry_natural_left j]

theorem arbitrary :
    ∃ (a : UnitChoice f g η) (b : CounitChoice f g ε)
      (U : SSet.{v}) (u : U ⟶ pairs f g η ε k)
      (v : U ⟶ cylinderMappingFiber (SSet.yonedaEquiv (vertex k ≫ a.map ≫ b.map)) (edgePoint k)),
      HasSimplicialHomotopyInverse u ∧ HasSimplicialHomotopyInverse v := by
  obtain ⟨a, b⟩ := choices f g η ε
  obtain ⟨U, u, v, hu, hv, _⟩ := comparison f g η ε k a b
  exact ⟨a, b, U, u, v, hu, hv⟩

theorem counit (α : RightFiller f g η ε) :
    ∃ z : Δ[0] ⟶ pairs f g η ε ε,
      (families f g η ε ε Δ[0] z).val =
        (CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex,
         CartesianMonoidalCategory.fst _ _ ≫
           SSet.yonedaEquiv.symm (Edge.CompStruct.idComp ε).simplex) := by
  obtain ⟨z, a, b⟩ := at_counit_pair f g η ε α
  exact ⟨z, (families_val f g η ε ε z).trans (Prod.ext a b)⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    Nonempty (Diagrams i i (Identity.unit A) (Identity.counit A) (Identity.counit A) Δ[1]) := by
  obtain ⟨α, _, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨z, _⟩ := counit i i _ _ α
  exact ⟨families i i _ _ _ Δ[1] (stdSimplex.isTerminalObj₀.from _ ≫ z)⟩

end

end LeanFormalizations.TransposeTrianglePairsTests
