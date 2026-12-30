module

import RiehlVerity.InfinityCosmos.IdentityPullbacks

/-! Test the two surjections, restriction and uniqueness with unrestricted probe. -/

open CategoryTheory Limits Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.IdentityPullbacksTests

open HomotopyTwoCategory AbsoluteLifting CospanCollapses DiagramLimits

section Pair

variable {C : Type u} [Category.{0} C] [SimplicialCategory C] (K : InfinityCosmos C) (A : C)

theorem left :
    ∃ (s : diagrams K (nerve Interval.{0}) A ⟶ of A)
      (ρ : s ≫ constant K (nerve WalkingCospan) A ⟶
        restriction K A (nerveMap (collapse WalkingPair.left))),
      Nonempty (RightLift.IsAbsKan (RightLift.mk s ρ)) :=
  IdentityPullbacks.hasLimit K A WalkingPair.left

theorem right :
    ∃ (s : diagrams K (nerve Interval.{0}) A ⟶ of A)
      (ρ : s ≫ constant K (nerve WalkingCospan) A ⟶
        restriction K A (nerveMap (collapse WalkingPair.right))),
      Nonempty (RightLift.IsAbsKan (RightLift.mk s ρ)) :=
  IdentityPullbacks.hasLimit K A WalkingPair.right

end Pair

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
  (A : D) {J : Type v} (j : J) {P : HomotopyTwoCategory D}
  (p : P ⟶ diagrams K (nerve Interval.{v}) A)

theorem changeParameter :
    DiagramLimits.HasLimit K (nerve (WidePullbackShape J)) A
      (p ≫ restriction K A (nerveMap (collapse j))) := by
  obtain ⟨s, ρ, ⟨H⟩⟩ := IdentityPullbacks.hasLimit K A j
  exact ⟨_, _, ⟨restrictRight H p⟩⟩

theorem unique :
    ∃ (s : diagrams K (nerve Interval.{v}) A ⟶ of A)
      (ρ : s ≫ constant K (nerve (WidePullbackShape J)) A ⟶
        restriction K A (nerveMap (collapse j))),
      ∀ (X : HomotopyTwoCategory D) (h : X ⟶ diagrams K (nerve Interval.{v}) A) (k : X ⟶ of A)
        (χ : k ≫ constant K (nerve (WidePullbackShape J)) A ⟶
          h ≫ restriction K A (nerveMap (collapse j))),
        ∃! β : k ⟶ h ≫ s, rightFactor (RightLift.mk s ρ) h k β = χ := by
  obtain ⟨s, ρ, H⟩ := IdentityPullbacks.hasLimit K A j
  exact ⟨s, ρ, fun X h k χ ↦ ((isAbsKan_iff_bijective_rightFactor _).mp H X h k).existsUnique χ⟩

end LeanFormalizations.InfinityCosmos.IdentityPullbacksTests
