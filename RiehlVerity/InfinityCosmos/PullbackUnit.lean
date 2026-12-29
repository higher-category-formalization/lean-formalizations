module

public import RiehlVerity.InfinityCosmos.TransposePullback
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingAdjunction
import Mathlib.CategoryTheory.Yoneda

/-!
# Detecting pullback squares by the unit

[Elements, Exercise 4.3.v](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=131), pp. 117–118,
with Definition 4.3.8. After transposition, the lifting test into each
reindexed square is postcomposition with the unit up to coherence.
Yoneda detects invertibility at the identity parameter, while invertibility
of the component gives every reindexed test. The criterion works for
any adjunction on the actual restriction, with no counit condition.

Existence uses pullbacks of families in the square formulation of 4.3.8.
We do not identify arbitrary indexing shapes or construct the fibered
adjunction of Corollary 4.3.5 here.

Mathlib, Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
[Adjunction transposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L88-L102)
by Yuma Mizuno and Joël Riou (copyright 2025 Yuma Mizuno),
[whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L81-L116)
by Yuma Mizuno (copyright 2021) and
[Yoneda detection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Yoneda.lean#L897)
by Kim Morrison (copyright 2017).
-/

public section

open CategoryTheory SimplicialCategory Bicategory SSet
open scoped Simplicial
universe v u

namespace LeanFormalizations.InfinityCosmos.PullbackUnit
open HomotopyTwoCategory DiagramLimits AbsoluteLifting TransposePullback
noncomputable section

section General
variable {M : Type*} [Bicategory M] {B C X D : M}
    {f : B ⟶ C} {r : C ⟶ B} (a : Bicategory.Adjunction f r)

private theorem transpose_map (k b : X ⟶ B) (β : k ⟶ b) :
    a.homEquiv₂ (β ▷ f) = β ≫ (ρ_ b).inv ≫ b ◁ a.unit ≫ (α_ b f r).inv := by
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  have h := whisker_exchange β a.unit
  rw [whiskerRight_comp, whiskerRight_id] at h
  apply (cancel_mono (α_ b f r).hom).mp
  simp only [Category.assoc] at h ⊢
  rw [h]
  simp

private theorem probes (b : X ⟶ B) :
    (∀ k : X ⟶ B, Function.Bijective (fun β : k ⟶ b ↦ β ▷ f)) ↔ IsIso (b ◁ a.unit) := by
  rw [← isIso_comp_right_iff (b ◁ a.unit) (α_ b f r).inv,
    ← isIso_comp_left_iff (ρ_ b).inv, isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun k ↦ ?_
  have e := (a.homEquiv₂ (g := k) (h := b ≫ f)).bijective
  rw [← e.of_comp_iff']
  simp only [Function.comp_def, transpose_map]

/-- An identity-cell absolute right lifting through a left adjoint is
detected by the unit at the proposed lift. -/
theorem absolute_iff (d : D ⟶ B) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk d (𝟙 (d ≫ f)))) ↔ IsIso (d ◁ a.unit) := by
  rw [identityLift_iff]
  constructor
  · intro H
    have e := (probes a _).mp (H D (𝟙 D))
    rwa [comp_whiskerLeft, isIso_comp_left_iff, isIso_comp_right_iff, id_whiskerLeft,
      isIso_comp_left_iff, isIso_comp_right_iff] at e
  · intro H X h
    apply (probes a _).mpr
    rw [comp_whiskerLeft]
    infer_instance

end General

open scoped MonoidalCategory
variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (A : C)
    {D : C}

local notation "R" => restriction K A cospan
local notation "P" => diagrams K (Λ[2, 2]) A
local notation "S" => diagrams K (Δ[1] ⊗ Δ[1]) A

/-- Exercise 4.3.v, for any choice of the displayed adjunction. -/
theorem iff_isIso {ran : P ⟶ S} (a : Bicategory.Adjunction R ran) (d : of D ⟶ S) :
    IsPullbackFamily K A d ↔ IsIso (d ◁ a.unit) :=
  absolute_iff a d

/-- A pullback of the identity family suffices for all parameters and cospans. -/
theorem all_iff :
    (∀ (X : C) (c : of X ⟶ P), ∃ d : of X ⟶ S, d ≫ R = c ∧ IsPullbackFamily K A d) ↔
      ∃ ran : P ⟶ S, ran ≫ R = 𝟙 P ∧ IsPullbackFamily K A ran := by
  constructor
  · intro H
    exact H _ (𝟙 P)
  · rintro ⟨ran, e, H⟩ X c
    refine ⟨c ≫ ran, by rw [Strict.assoc, e, Strict.comp_id], ?_⟩
    apply (identityLift_iff _ _).mpr
    intro Z h k
    rw [← Strict.assoc]
    exact (identityLift_iff _ _).mp H Z (h ≫ c) k

private theorem changeTarget {M : Type*} [Bicategory M] {B E : M}
    (f : B ⟶ E) (r : E ⟶ B) {g : E ⟶ E} (e : r ≫ f = g)
    (H : Nonempty (RightLift.IsAbsKan (RightLift.mk r (𝟙 (r ≫ f))))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk r (eqToHom e))) := by
  subst g
  exact H

/-- Starting with pullbacks of every cospan family, construct the adjunction
on the universal family with counit given by its restriction equality. -/
theorem exists_adjunction
    (H : ∀ (X : C) (c : of X ⟶ P), ∃ d : of X ⟶ S, d ≫ R = c ∧ IsPullbackFamily K A d) :
    ∃ (ran : P ⟶ S) (e : ran ≫ R = 𝟙 P) (a : Bicategory.Adjunction R ran),
      a.counit = eqToHom e ∧ ∀ (X : C) (d : of X ⟶ S),
        IsPullbackFamily K A d ↔ IsIso (d ◁ a.unit) := by
  obtain ⟨ran, e, h⟩ := (all_iff K A).mp H
  obtain ⟨t⟩ := changeTarget R ran e h
  exact ⟨ran, e, AbsoluteLiftingAdjunction.adjunctionOfAbsoluteRightLift (eqToHom e) t,
    rfl, fun _ d ↦ iff_isIso K A _ d⟩

end
end LeanFormalizations.InfinityCosmos.PullbackUnit
