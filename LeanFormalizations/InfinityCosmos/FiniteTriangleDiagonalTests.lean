module

import LeanFormalizations.InfinityCosmos.FiniteTriangleDiagonal
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Compare the finite restriction with the diagonal on families

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.FiniteTriangleDiagonalTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories
open FiniteStage PrescribedTriangle

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
    [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

local notation "Z" => spaceOverTriangles f g η ε
open CartesianMonoidalCategory (lift fst snd)

local notation "A₁" => leftSpace f g η ε
local notation "A₂" => rightSpace f g η ε

theorem families (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    ∃ (x : (eligibleCounitRepresentatives f g : SSet) _⦋0⦌)
      (s : A₁ ⟶ Z) (l : A₁ ⟶ cylinderMappingFiber x x)
      (r : A₂ ⟶ cylinderMappingFiber x x),
      HasSimplicialHomotopyInverse s ∧ HasSimplicialHomotopyInverse l ∧
      HasSimplicialHomotopyInverse (l ⊗ₘ r) ∧
      ∀ {K : SSet.{v}} (u : K ⟶ A₁),
        u ≫ s ≫ projection f g η ε ≫ (l ⊗ₘ r) = lift (u ≫ l) (u ≫ l) := by
  obtain ⟨x, s, l, r, _, _, hs, hl, _, he, g₁, g₂⟩ :=
    FiniteStage.diagonal f g η ε α β
  refine ⟨x, s, l, r, hs, hl, he, ?_⟩
  intro K u
  rw [← Category.assoc s, g₁, g₂]
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem relative (adj : Bicategory.Adjunction f g)
    (hu : adj.unit = edgeTwoCell η) (hc : adj.counit = edgeTwoCell ε)
    {K L : SSet.{v}} (j : K ⟶ L) [Mono j] (a : K ⟶ Z) (b : L ⟶ A₂)
    (h : a ≫ projection f g η ε ≫ snd _ _ = j ≫ b) :
    ∃ w : L ⟶ Z, j ≫ w = a ∧ w ≫ projection f g η ε ≫ snd _ _ = b ∧
      j ≫ w ≫ firstDiagram f g η ε = a ≫ firstDiagram f g η ε ∧
      j ≫ w ≫ secondDiagram f g η ε = a ≫ secondDiagram f g η ε := by
  obtain ⟨β, α⟩ := (exists_adjunction_iff f g η ε).mp ⟨adj, hu, hc⟩
  have := trivial_rightProjection f g η ε α β j (inferInstanceAs (Mono j))
  have sq : CommSq a j (projection f g η ε ≫ snd _ _) b := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right, by rw [← Category.assoc, sq.fac_left],
    by rw [← Category.assoc, sq.fac_left]⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ x : (eligibleCounitRepresentatives i i : SSet) _⦋0⦌,
      Nonempty (Δ[1] ⟶ cylinderMappingFiber x x) := by
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨x, _, l, _⟩ := families i i _ _ α β
  exact ⟨x, ⟨SSet.const (leftVertexEquiv i i _ _ β) ≫ l⟩⟩

end

end LeanFormalizations.FiniteTriangleDiagonalTests
