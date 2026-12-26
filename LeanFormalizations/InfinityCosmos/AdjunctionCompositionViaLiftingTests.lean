import LeanFormalizations.InfinityCosmos.AdjunctionCompositionViaLifting

/-!
# Regression for RV Exercise 2.4.iv

Use the actual two supplied adjunctions, normalized inner counit triangle,
pasted factorization over arbitrary probes, and reconstructed adjunction.
The stock composite is compared only after the pasted construction.
-/

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.AdjunctionCompositionViaLiftingTests

open AbsoluteLifting AbsoluteLiftingAdjunction

section

variable {D : Type u} [Bicategory.{w, v} D] {A B C X : D}
    {f : B ⟶ A} {r : A ⟶ B} {g : C ⟶ B} {s : B ⟶ C}
    (a : Bicategory.Adjunction f r) (b : Bicategory.Adjunction g s)

/-- The actual inner triangle has the original restricted lift and
the normalized counit. -/
theorem restricted_triangle :
    (restrictCounitLift b r).lift = r ≫ s ∧
      (restrictCounitLift b r).counit =
        (α_ r s g).hom ≫ r ◁ b.counit ≫ (ρ_ r).hom :=
  ⟨rfl, rfl⟩

theorem restricted_factor_bijective (h : X ⟶ A) (k : X ⟶ C) :
    Function.Bijective (rightFactor (restrictCounitLift b r) h k) :=
  (isAbsKan_iff_bijective_rightFactor (restrictCounitLift b r)).mp
    (restrictCounitLift_isAbsKan b r) X h k

/-- Lemma 2.4.1 applied to the exact two original counit triangles. -/
theorem pasted_factor (h : X ⟶ A) (k : X ⟶ C) :
    rightFactor (pastedAdjunctionLift a b) h k =
      (Iso.homCongr (α_ k g f) (Iso.refl (h ≫ 𝟙 A))) ∘
        rightFactor (RightLift.mk r a.counit) h (k ≫ g) ∘
        rightFactor (restrictCounitLift b r) h k :=
  rightFactor_pasteRight (RightLift.mk r a.counit) (restrictCounitLift b r) h k

theorem pasted_factor_bijective (h : X ⟶ A) (k : X ⟶ C) :
    Function.Bijective (rightFactor (pastedAdjunctionLift a b) h k) :=
  (isAbsKan_iff_bijective_rightFactor (pastedAdjunctionLift a b)).mp
    (pastedAdjunctionLift_isAbsKan a b) X h k

/-- An actual composite adjunction with the original supplied pasted counit. -/
theorem pasted_counit_readback :
    (compViaAbsoluteLifting a b).counit = (pastedAdjunctionLift a b).counit :=
  rfl

theorem pasted_counit_formula :
    (compViaAbsoluteLifting a b).counit =
      (α_ (r ≫ s) g f).inv ≫
        ((α_ r s g).hom ≫ r ◁ b.counit ≫ (ρ_ r).hom) ▷ f ≫ a.counit :=
  compViaAbsoluteLifting_counit a b

theorem stock_counit_readback :
    (compViaAbsoluteLifting a b).counit = (b.comp a).counit :=
  compViaAbsoluteLifting_counit_eq_comp a b

end

end LeanFormalizations.InfinityCosmos.AdjunctionCompositionViaLiftingTests
