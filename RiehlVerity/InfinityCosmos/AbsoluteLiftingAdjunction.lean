module

public import Mathlib.CategoryTheory.Bicategory.Kan.Adjunction
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Units and counits as absolute liftings

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 2.3.5,
Lemma 2.3.7 and Exercise 2.3.iii. For arbitrary bicategories, characterize
the specified unit and counit by absolute lifting properties of the
identity. Transposition handles every parameter object. In the converse,
restriction along the left adjoint supplies the unit and the first triangle.
Uniqueness in the right lift then gives the second triangle.

The unit characterization uses Mathlib's
[absolute left Kan lift and adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/Adjunction.lean#L128-L200)
directly. The construction of an adjunction from the right lift adapts
the proof of `LeftLift.IsKan.adjunction` there by dualizing the pasting
calculation. Copyright (c) 2024 Yuma Mizuno. We use the
[right lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L342-L399)
and [absolute right Kan lift API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L244-L329)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno), and the
[mate bijection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L88-L112)
by Yuma Mizuno and Joël Riou (copyright (c) 2025 Yuma Mizuno).
All rights reserved. Mathlib and the adaptation are licensed under
Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

noncomputable section

variable {D : Type u} [Bicategory.{w, v} D] {A B X : D} {f : B ⟶ A} {r : A ⟶ B}

/-- Transpose a 2-cell into the restriction of the identity along any
parameter h. The right unitor identifies that restriction with h. -/
def rightLiftEquiv (a : Bicategory.Adjunction f r) (k : X ⟶ B) (h : X ⟶ A) :
    (k ≫ f ⟶ h ≫ 𝟙 A) ≃ (k ⟶ h ≫ r) :=
  (Iso.homCongr (Iso.refl _) (ρ_ h)).trans a.homEquiv₂

/-- The inverse transpose is composition with the restricted counit. -/
theorem rightLiftEquiv_symm_apply (a : Bicategory.Adjunction f r) {k : X ⟶ B} {h : X ⟶ A}
    (β : k ⟶ h ≫ r) :
    (rightLiftEquiv a k h).symm β =
      β ▷ f ≫ ((RightLift.mk r a.counit).whisker h).counit := by
  change 𝟙 _ ≫ (β ▷ f ≫ (α_ h r f).hom ≫ h ◁ a.counit ≫ (ρ_ h).hom) ≫ (ρ_ h).inv = _
  simp
  rfl

/-- The counit presents the right adjoint as an absolute right lift of
the identity through the left adjoint. -/
def isAbsoluteRightKanLift (a : Bicategory.Adjunction f r) :
    RightLift.IsAbsKan (RightLift.mk r a.counit) := by
  intro X h
  refine RightLift.IsKan.mk (fun s ↦ RightLift.homMk
    (rightLiftEquiv a s.lift h s.counit) ?_) ?_
  · exact (rightLiftEquiv_symm_apply a _).symm.trans
      ((rightLiftEquiv a s.lift h).symm_apply_apply s.counit)
  · intro s τ
    ext
    apply (rightLiftEquiv a s.lift h).symm.injective
    exact (rightLiftEquiv_symm_apply a (k := s.lift) (h := h) τ.left).trans
      ((RightLift.w τ).trans ((rightLiftEquiv a s.lift h).symm_apply_apply s.counit).symm)

/-- The right triangle follows from the left triangle by uniqueness
in the right lift and interchange of the counit with itself. -/
theorem right_triangle_of_lift {t : RightLift f (𝟙 A)}
    (H : RightLift.IsKan t) (η : 𝟙 B ⟶ f ≫ t.lift)
    (hη : leftZigzag η t.counit = (λ_ f).hom ≫ (ρ_ f).inv) :
    rightZigzag η t.counit = (ρ_ t.lift).hom ≫ (λ_ t.lift).inv := by
  apply (cancel_mono (λ_ _).hom).mp
  apply H.hom_ext
  calc
    _ = 𝟙 _ ⊗≫ rightZigzag η t.counit ▷ f ⊗≫ t.counit := by
      bicategory
    _ = 𝟙 _ ⊗≫ t.lift ◁ η ▷ f ⊗≫
        (t.counit ▷ (t.lift ≫ f) ≫ 𝟙 A ◁ t.counit) ⊗≫ 𝟙 _ := by
      rw [rightZigzag]
      bicategory
    _ = 𝟙 _ ⊗≫ t.lift ◁ (η ▷ f ⊗≫ f ◁ t.counit) ⊗≫ t.counit := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [← leftZigzag, hη]
      bicategory

/-- The identity lift and its restriction along f suffice to construct
an adjunction with the specified counit. -/
def adjunctionOfRightLift {t : RightLift f (𝟙 A)}
    (H : RightLift.IsKan t) (H' : RightLift.IsKan (t.whisker f)) :
    Bicategory.Adjunction f t.lift :=
  let η : 𝟙 B ⟶ f ≫ t.lift := H'.desc (.mk _ ((λ_ f).hom ≫ (ρ_ f).inv))
  have hη : leftZigzag η t.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
    have h := H'.fac (.mk _ ((λ_ f).hom ≫ (ρ_ f).inv))
    simp at h
    simp [leftZigzag, bicategoricalComp]
    exact h
  { unit := η
    counit := t.counit
    left_triangle := hη
    right_triangle := right_triangle_of_lift H η hη }

/-- Construct the adjunction from an absolute right lift. -/
def adjunctionOfAbsoluteRightLift (ε : r ≫ f ⟶ 𝟙 A)
    (H : RightLift.IsAbsKan (RightLift.mk r ε)) : Bicategory.Adjunction f r :=
  adjunctionOfRightLift H.isKan (H f)

theorem adjunctionOfAbsoluteRightLift_counit (ε : r ≫ f ⟶ 𝟙 A)
    (H : RightLift.IsAbsKan (RightLift.mk r ε)) :
    (adjunctionOfAbsoluteRightLift ε H).counit = ε := rfl

/-- Mathlib's adjunction from an absolute left lift has exactly the
specified unit. -/
theorem adjunctionOfAbsoluteLeftLift_unit (η : 𝟙 B ⟶ f ≫ r)
    (H : LeftLift.IsAbsKan (LeftLift.mk f η)) :
    (LeftLift.IsAbsKan.adjunction (LeftLift.mk f η) H).unit = η := rfl

/-- Elements, Lemma 2.3.7, unit form. -/
theorem unit_iff_isAbsoluteLeftLift (η : 𝟙 B ⟶ f ≫ r) :
    (∃ a : Bicategory.Adjunction f r, a.unit = η) ↔
      Nonempty (LeftLift.IsAbsKan (LeftLift.mk f η)) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.isAbsoluteLeftKanLift⟩
  · rintro ⟨H⟩
    exact ⟨LeftLift.IsAbsKan.adjunction (LeftLift.mk f η) H, rfl⟩

/-- Elements, Lemma 2.3.7, counit form. -/
theorem counit_iff_isAbsoluteRightLift (ε : r ≫ f ⟶ 𝟙 A) :
    (∃ a : Bicategory.Adjunction f r, a.counit = ε) ↔
      Nonempty (RightLift.IsAbsKan (RightLift.mk r ε)) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨isAbsoluteRightKanLift a⟩
  · rintro ⟨H⟩
    exact ⟨adjunctionOfAbsoluteRightLift ε H, rfl⟩

end

end LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction
