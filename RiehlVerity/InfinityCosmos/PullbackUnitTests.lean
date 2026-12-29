module

import RiehlVerity.InfinityCosmos.PullbackUnit

/-! # Unit detection against actual probes and transposed families -/

open CategoryTheory SimplicialCategory Bicategory SSet
open scoped Simplicial MonoidalCategory
universe v u

namespace LeanFormalizations.InfinityCosmos.PullbackUnitTests
open HomotopyTwoCategory DiagramLimits AbsoluteLifting TransposePullback PullbackUnit

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (A : C)
    {D : C}

local notation "R" => restriction K A cospan
local notation "P" => diagrams K (Λ[2, 2]) A
local notation "S" => diagrams K (Δ[1] ⊗ Δ[1]) A

theorem from_probes {ran : P ⟶ S} (a : Bicategory.Adjunction R ran) (d : of D ⟶ S)
    (H : ∀ (Z : HomotopyTwoCategory C) (h : Z ⟶ of D) (k : Z ⟶ S),
      Function.Bijective (rightFactor (RightLift.mk d (𝟙 (d ≫ R))) h k)) :
    IsIso (d ◁ a.unit) :=
  (iff_isIso K A a d).mp ((isAbsKan_iff_bijective_rightFactor _).mpr H)

theorem to_probes {ran : P ⟶ S} (a : Bicategory.Adjunction R ran) (d : of D ⟶ S)
    (H : IsIso (d ◁ a.unit)) (Z : C) (h : of Z ⟶ of D) (k : of Z ⟶ S) :
    Function.Bijective (rightFactor (RightLift.mk d (𝟙 (d ≫ R))) h k) :=
  (isAbsKan_iff_bijective_rightFactor _).mp ((iff_isIso K A a d).mpr H) (of Z) h k

theorem swap {ran : P ⟶ S} (a : Bicategory.Adjunction R ran) (d : of D ⟶ S) :
    IsIso (d ◁ a.unit) ↔ IsIso ((d ≫ restriction K A (β_ Δ[1] Δ[1]).hom) ◁ a.unit) :=
  (iff_isIso K A a d).symm.trans
    ((TransposePullback.transpose K A d).trans (iff_isIso K A a _))

/-- A single universal square supplies all pullbacks and an invertible counit. -/
theorem universal (r : P ⟶ S) (e : r ≫ R = 𝟙 P) (h : IsPullbackFamily K A r) :
    ∃ (u : P ⟶ S) (a : Bicategory.Adjunction R u), IsIso a.counit ∧
      ∀ (X : C) (d : of X ⟶ S), IsPullbackFamily K A d ↔ IsIso (d ◁ a.unit) := by
  obtain ⟨u, w, a, ha, H⟩ := exists_adjunction K A ((all_iff K A).mpr ⟨r, e, h⟩)
  exact ⟨u, a, by rw [ha]; infer_instance, H⟩

end LeanFormalizations.InfinityCosmos.PullbackUnitTests
