module

public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

/-!
# Adjunctions as absolute lifts by direct pasting

Riehl–Verity, *Elements of ∞-Category Theory* (2022), Exercise 2.3.iii.
Use triangle identities and interchange directly for the right-lifting
direction, instead of a transpose bijection. The remaining three directions
are the direct pasting proofs in the existing Shared and Mathlib modules.

The proof is the right-lift counterpart of Mathlib's
`Adjunction.isAbsoluteLeftKanLift` in
https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/Adjunction.lean
by Yuma Mizuno (copyright 2024), Apache-2.0.
All rights reserved. Adapted material is licensed under Apache-2.0.
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory
open scoped Bicategory

universe w v u

namespace LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

noncomputable section

variable {D : Type u} [Bicategory.{w, v} D] {A B : D} {f : B ⟶ A} {r : A ⟶ B}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The specified counit is an absolute right lift, proved by pasting
the two triangle identities rather than by a mate equivalence. -/
def isAbsoluteRightKanLift_pasting (adj : Bicategory.Adjunction f r) :
    RightLift.IsAbsKan (RightLift.mk r adj.counit) := fun {X} h ↦
  .mk (fun s ↦ RightLift.homMk
    (𝟙 _ ⊗≫ s.lift ◁ adj.unit ⊗≫ s.counit ▷ r ⊗≫ 𝟙 _ : s.lift ⟶ h ≫ r) <|
      calc _
      _ = 𝟙 _ ⊗≫ s.lift ◁ adj.unit ▷ f ⊗≫
          (s.counit ▷ (r ≫ f) ≫ (h ≫ 𝟙 A) ◁ adj.counit) ⊗≫ 𝟙 _ := by
        dsimp only [RightLift.whisker_lift, RightLift.whisker_counit,
          CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self]
        bicategory
      _ = 𝟙 _ ⊗≫ s.lift ◁ leftZigzag adj.unit adj.counit ⊗≫ s.counit := by
        rw [← whisker_exchange]
        bicategory
      _ = s.counit := by
        rw [adj.left_triangle]
        bicategory) <| by
    intro s τ₀
    ext
    let τ : s.lift ⟶ h ≫ r := τ₀.left
    have hτ : τ ▷ f ⊗≫ h ◁ adj.counit = s.counit := by
      simpa [bicategoricalComp] using RightLift.w τ₀
    calc τ
      _ = 𝟙 _ ⊗≫ τ ⊗≫ h ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [adj.right_triangle]
        bicategory
      _ = 𝟙 _ ⊗≫ (s.lift ◁ adj.unit ≫ τ ▷ (f ≫ r)) ⊗≫
          h ◁ adj.counit ▷ r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange τ adj.unit, rightZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ s.lift ◁ adj.unit ⊗≫
          (τ ▷ f ⊗≫ h ◁ adj.counit) ▷ r ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [hτ]
        dsimp only [CostructuredArrow.homMk_left]

/-- The exact same original counit iff, using the direct pasting proof
in the forward direction and the specified counit construction in reverse. -/
theorem counit_iff_isAbsoluteRightLift_pasting (ε : r ≫ f ⟶ 𝟙 A) :
    (∃ a : Bicategory.Adjunction f r, a.counit = ε) ↔
      Nonempty (RightLift.IsAbsKan (RightLift.mk r ε)) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨isAbsoluteRightKanLift_pasting a⟩
  · rintro ⟨H⟩
    exact ⟨adjunctionOfAbsoluteRightLift ε H, rfl⟩

/-- The two proofs supply the same factor for every actual probe and supplied
right-lifting cone, by uniqueness with the original counit. -/
theorem pasting_desc_eq_existing (adj : Bicategory.Adjunction f r)
    {X : D} (h : X ⟶ A) (s : RightLift f (h ≫ 𝟙 A)) :
    ((isAbsoluteRightKanLift_pasting adj) h).desc s =
      ((isAbsoluteRightKanLift adj) h).desc s := by
  apply ((isAbsoluteRightKanLift_pasting adj) h).hom_ext
  simp only [RightLift.IsKan.fac]

end

end LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

open CategoryTheory Bicategory
open scoped Bicategory
open LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction
universe w' v' u'
section
variable {D' : Type u'} [Bicategory.{w',v'} D'] {A' B' X' : D'}
variable {f' : B' ⟶ A'} {r' : A' ⟶ B'}
variable (a' : Bicategory.Adjunction f' r') (h' : X' ⟶ A')
variable (s' : RightLift f' (h' ≫ 𝟙 A'))
example :
    ((isAbsoluteRightKanLift_pasting a') h').desc s' =
      (𝟙 _ ⊗≫ s'.lift ◁ a'.unit ⊗≫ s'.counit ▷ r' ⊗≫ 𝟙 _ : s'.lift ⟶ h' ≫ r') := rfl
end
