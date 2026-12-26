module

import LeanFormalizations.InfinityCosmos.TransposeCommonFace
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Checks for the span over the common face

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.TransposeCommonFaceTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories
open Pairs PrescribedTriangle

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
    [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

open TransposeCommonFace

local notation "R" => rim (doubleWhisker f g η) (counitDiagonal f g ε) ε
local notation "Z" => space f g η ε
local notation "P" => projection f g η ε
local notation "M" => missing f g η ε

theorem arbitrary {K : SSet.{v}} (z : K ⟶ Z) :
    let D := family f g η ε z
    let b := (families f g η ε ε K (z ≫ P)).val
    stdSimplex.δ 0 ▷ K ≫ D = CartesianMonoidalCategory.fst _ K ≫ HornFamilies.firstSquare f g ε ∧
    stdSimplex.δ 1 ▷ K ≫ D = b.2 ∧
    stdSimplex.δ 2 ▷ K ≫ D =
      uncurry (z ≫ M ≫ JointTetrahedron.triangle R ≫ underlying Δ[2] (sHom Y Y)) ∧
    stdSimplex.δ 3 ▷ K ≫ D = b.1 ≫ eHomWhiskerLeft SSet Y (f : X ⟶ Y) := by
  obtain ⟨a, b, c⟩ := family_boundary f g η ε z
  rw [families_val]
  refine ⟨a, b, missing_family f g η ε z, ?_⟩
  rw [← Category.assoc (z ≫ P)]
  exact c

theorem relative {K L : SSet.{v}} (j : K ⟶ L) [Mono j] (a : K ⟶ Z)
    (w : L ⟶ JointTetrahedron.middle R) (h : a ≫ M = j ≫ w) :
    ∃ z : L ⟶ Z, Δ[3] ◁ j ≫ family f g η ε z = family f g η ε a ∧ z ≫ M = w := by
  have := trivial_missing f g η ε j (inferInstanceAs (Mono j))
  have sq : CommSq a j M w := ⟨h⟩
  exact ⟨sq.lift, by rw [← family_natural, sq.fac_left], sq.fac_right⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    Nonempty (Δ[1] ⟶ space i i (Identity.unit A) (Identity.counit A)) := by
  obtain ⟨α, _, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨x, _⟩ := at_counit_pair i i _ _ α
  obtain ⟨v, _⟩ := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (trivial_projection i i (Identity.unit A) (Identity.counit A))
  exact ⟨stdSimplex.isTerminalObj₀.from _ ≫ x ≫ v⟩

end

end LeanFormalizations.TransposeCommonFaceTests
