import LeanFormalizations.InfinityCosmos.AbsoluteLiftingPastingAdjunction

/-!
# Direct pasting tests for RV Exercise 2.3.iii

All four directions retain the originally specified unit or counit.
For arbitrary moving probes and lifts, test the actual pasted factors,
their defining equations, and uniqueness. The right-hand comparison to
the older transpose proof is a separate check, not a proof of the new
factor.
-/

open CategoryTheory Bicategory
open scoped Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.AbsoluteLiftingPastingAdjunctionTests

open AbsoluteLiftingAdjunction

section

variable {D : Type u} [Bicategory.{w, v} D] {A B X : D}
    {f : B ⟶ A} {r : A ⟶ B}

/-- Both fixed-cell equivalences from the original Lemma 2.3.7. -/
theorem fixed_unit_iff (η : 𝟙 B ⟶ f ≫ r) :
    (∃ a : Bicategory.Adjunction f r, a.unit = η) ↔
      Nonempty (LeftLift.IsAbsKan (LeftLift.mk f η)) :=
  unit_iff_isAbsoluteLeftLift η

theorem fixed_counit_iff (ε : r ≫ f ⟶ 𝟙 A) :
    (∃ a : Bicategory.Adjunction f r, a.counit = ε) ↔
      Nonempty (RightLift.IsAbsKan (RightLift.mk r ε)) :=
  counit_iff_isAbsoluteRightLift_pasting ε

/-- The given unit is literally the reconstructed adjunction's unit. -/
theorem fixed_unit_readback (η : 𝟙 B ⟶ f ≫ r)
    (H : LeftLift.IsAbsKan (LeftLift.mk f η)) :
    (LeftLift.IsAbsKan.adjunction (LeftLift.mk f η) H).unit = η :=
  adjunctionOfAbsoluteLeftLift_unit η H

/-- The given counit is literally the reconstructed adjunction's counit. -/
theorem fixed_counit_readback (ε : r ≫ f ⟶ 𝟙 A)
    (H : RightLift.IsAbsKan (RightLift.mk r ε)) :
    (adjunctionOfAbsoluteRightLift ε H).counit = ε :=
  adjunctionOfAbsoluteRightLift_counit ε H

variable (a : Bicategory.Adjunction f r)

/-- The pinned left-forward proof uses the actual paste at every probe. -/
theorem left_factor (h : X ⟶ B) (s : LeftLift r (h ≫ 𝟙 B)) :
    (a.isAbsoluteLeftKanLift h).desc s =
      (𝟙 _ ⊗≫ s.unit ▷ f ⊗≫ s.lift ◁ a.counit ⊗≫ 𝟙 _ : h ≫ f ⟶ s.lift) :=
  rfl

theorem left_factor_fac (h : X ⟶ B) (s : LeftLift r (h ≫ 𝟙 B)) :
    ((LeftLift.mk f a.unit).whisker h).unit ≫
      (a.isAbsoluteLeftKanLift h).desc s ▷ r = s.unit :=
  (a.isAbsoluteLeftKanLift h).fac s

theorem left_factor_unique (h : X ⟶ B) (s : LeftLift r (h ≫ 𝟙 B))
    (τ : h ≫ f ⟶ s.lift)
    (e : ((LeftLift.mk f a.unit).whisker h).unit ≫ τ ▷ r = s.unit) :
    τ = (a.isAbsoluteLeftKanLift h).desc s :=
  (a.isAbsoluteLeftKanLift h).hom_ext (e.trans ((a.isAbsoluteLeftKanLift h).fac s).symm)

/-- The new right-forward proof uses the actual paste at every probe. -/
theorem right_factor (h : X ⟶ A) (s : RightLift f (h ≫ 𝟙 A)) :
    ((isAbsoluteRightKanLift_pasting a) h).desc s =
      (𝟙 _ ⊗≫ s.lift ◁ a.unit ⊗≫ s.counit ▷ r ⊗≫ 𝟙 _ : s.lift ⟶ h ≫ r) :=
  rfl

theorem right_factor_fac (h : X ⟶ A) (s : RightLift f (h ≫ 𝟙 A)) :
    ((isAbsoluteRightKanLift_pasting a) h).desc s ▷ f ≫
      ((RightLift.mk r a.counit).whisker h).counit = s.counit :=
  ((isAbsoluteRightKanLift_pasting a) h).fac s

theorem right_factor_unique (h : X ⟶ A) (s : RightLift f (h ≫ 𝟙 A))
    (τ : s.lift ⟶ h ≫ r)
    (e : τ ▷ f ≫ ((RightLift.mk r a.counit).whisker h).counit = s.counit) :
    τ = ((isAbsoluteRightKanLift_pasting a) h).desc s :=
  ((isAbsoluteRightKanLift_pasting a) h).hom_ext
    (e.trans (((isAbsoluteRightKanLift_pasting a) h).fac s).symm)

/-- The separately proved mate-transpose construction gives the same map. -/
theorem factor_agreement (h : X ⟶ A) (s : RightLift f (h ≫ 𝟙 A)) :
    ((isAbsoluteRightKanLift_pasting a) h).desc s =
      ((isAbsoluteRightKanLift a) h).desc s :=
  pasting_desc_eq_existing a h s

end

end LeanFormalizations.InfinityCosmos.AbsoluteLiftingPastingAdjunctionTests
