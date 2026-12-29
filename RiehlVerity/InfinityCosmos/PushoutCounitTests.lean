module

import RiehlVerity.InfinityCosmos.PushoutCounit

/-! # Applying both tests to actual restrictions and arbitrary parameters -/

open CategoryTheory SimplicialCategory Bicategory SSet
open scoped Simplicial MonoidalCategory
universe v u

namespace LeanFormalizations.InfinityCosmos.PushoutCounitTests

open HomotopyTwoCategory DiagramLimits AbsoluteLifting TransposePullback PushoutCounit
open LeanFormalizations.Quasicategories

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (A : C)
    {X : C}

local notation "R" => restriction K A span
local notation "S" => diagrams K (Δ[1] ⊗ Δ[1]) A
local notation "P" => diagrams K Λ[2, 0] A
local notation "Q" => diagrams K Λ[2, 2] A
local notation "U" => restriction K A cospan

theorem boundary :
    restriction K A PushoutCounit.coneIso.hom ≫
      restriction K A (simplicialJoinInr Δ[0] Λ[2, 2]) = U ∧
    restriction K A PushoutCounit.coconeIso.hom ≫
      restriction K A (simplicialJoinInl Λ[2, 0] Δ[0]) = R := by
  rw [← restriction_comp, cone_restriction, ← restriction_comp, cocone_restriction]
  exact ⟨rfl, rfl⟩

theorem left_factors (h : HasColimitsOfShape K Λ[2, 0] A) (c : of X ⟶ P) :
    ∃ d : of X ⟶ S, d ≫ R = c ∧
      ∀ (Y : C) (u : of Y ⟶ of X) (k : of Y ⟶ S),
        Function.Bijective (leftFactor (LeftLift.mk d (𝟙 (d ≫ R))) u k) := by
  obtain ⟨d, e, t⟩ := pushouts K A h X c
  exact ⟨d, e, fun Y ↦ (isAbsKan_iff_bijective_leftFactor _).mp t (of Y)⟩

theorem right_factors (h : HasLimitsOfShape K Λ[2, 2] A) (c : of X ⟶ Q) :
    ∃ d : of X ⟶ S, d ≫ U = c ∧
      ∀ (Y : C) (u : of Y ⟶ of X) (k : of Y ⟶ S),
        Function.Bijective (rightFactor (RightLift.mk d (𝟙 (d ≫ U))) u k) := by
  obtain ⟨d, e, t⟩ := pullbacks K A h X c
  exact ⟨d, e, fun Y ↦ (isAbsKan_iff_bijective_rightFactor _).mp t (of Y)⟩

theorem criteria (h : HasColimitsOfShape K Λ[2, 0] A) (g : HasLimitsOfShape K Λ[2, 2] A) :
    ∃ (l : P ⟶ S) (r : Q ⟶ S) (a : Bicategory.Adjunction l R) (b : Bicategory.Adjunction U r),
      IsIso a.unit ∧ IsIso b.counit ∧ ∀ (Y : C) (d : of Y ⟶ S),
        (IsPushoutFamily K A d ↔ IsIso (d ◁ a.counit)) ∧
        (IsPullbackFamily K A d ↔ IsIso (d ◁ b.unit)) := by
  obtain ⟨l, _, a, ea, ta⟩ := counit_test K A h
  obtain ⟨r, _, b, eb, tb⟩ := unit_test K A g
  exact ⟨l, r, a, b, by rw [ea]; infer_instance, by rw [eb]; infer_instance,
    fun Y d ↦ ⟨ta Y d, tb Y d⟩⟩

end LeanFormalizations.InfinityCosmos.PushoutCounitTests
