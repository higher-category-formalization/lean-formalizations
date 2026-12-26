module

import LeanFormalizations.InfinityCosmos.OmegaCommonLifting
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Checks for the finite projection with one triangle free

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.OmegaCommonLiftingTests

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
local notation "B" => leftSpace f g η ε
local notation "p" => projection f g η ε ≫ CartesianMonoidalCategory.fst _ _

theorem relative (adj : Bicategory.Adjunction f g)
    (hu : adj.unit = edgeTwoCell η) (hc : adj.counit = edgeTwoCell ε)
    {K L : SSet.{v}} (j : K ⟶ L) [Mono j] (a : K ⟶ Z) (b : L ⟶ B)
    (e : a ≫ p = j ≫ b) :
    ∃ z : L ⟶ Z, j ≫ z = a ∧ z ≫ p = b ∧
      j ≫ z ≫ firstDiagram f g η ε = a ≫ firstDiagram f g η ε ∧
      j ≫ z ≫ secondDiagram f g η ε = a ≫ secondDiagram f g η ε := by
  obtain ⟨β, α⟩ := (exists_adjunction_iff f g η ε).mp ⟨adj, hu, hc⟩
  have := trivial_leftProjection f g η ε α β j (inferInstanceAs (Mono j))
  have sq : CommSq a j p b := ⟨e⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right, by rw [← Category.assoc, sq.fac_left],
    by rw [← Category.assoc, sq.fac_left]⟩

theorem globalSection (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    ∃ s : B ⟶ Z, s ≫ p = 𝟙 B := by
  let A : (B).Subcomplex := ⊥
  have := trivial_leftProjection f g η ε α β A.ι (inferInstanceAs (Mono A.ι))
  have sq : CommSq (Subcomplex.isInitialBot.to Z) A.ι p (𝟙 B) := ⟨Subsingleton.elim _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    Nonempty (Δ[1] ⟶ spaceOverTriangles i i (Identity.unit A) (Identity.counit A)) := by
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨s, _⟩ := globalSection i i _ _ α β
  exact ⟨SSet.const (leftVertexEquiv i i _ _ β) ≫ s⟩

end

end LeanFormalizations.OmegaCommonLiftingTests
