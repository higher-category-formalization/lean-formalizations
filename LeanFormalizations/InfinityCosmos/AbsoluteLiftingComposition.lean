module

public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingRestriction
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Composition and cancellation of absolute lifting diagrams

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 2.4.1,
Exercise 2.4.ii and the left dual. For each test object and pair of
arrows, pasting the triangles composes their factorization maps up to
an associator. If the outer lift is absolute, cancellation of its
bijection detects exactly when the inner lift is absolute.

We use Mathlib's
[left lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L174-L234),
[right lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L342-L399),
[left Kan lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L144-L229)
and [right Kan lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L244-L329)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno), the
[transport of morphisms by isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean#L39-L51)
by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov), and
[cancellation of bijections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Basic.lean#L355-L357)
by Johannes Hölzl and Mario Carneiro (copyright (c) 2016 Johannes Hölzl).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.AbsoluteLifting

variable {K : Type u} [Bicategory.{w, v} K] {A B C D X : K}
    {f : B ⟶ A} {g : C ⟶ B} {h : D ⟶ A}

/-- Paste two right lift diagrams through the composite arrow. -/
def pasteRight (t : RightLift f h) (s : RightLift g t.lift) : RightLift (g ≫ f) h :=
  .mk s.lift ((α_ s.lift g f).inv ≫ s.counit ▷ f ≫ t.counit)

@[simp] theorem pasteRight_lift (t : RightLift f h) (s : RightLift g t.lift) :
    (pasteRight t s).lift = s.lift := rfl

@[simp] theorem pasteRight_counit (t : RightLift f h) (s : RightLift g t.lift) :
    (pasteRight t s).counit = (α_ s.lift g f).inv ≫ s.counit ▷ f ≫ t.counit := rfl

/-- The pasted right factorization map is the composite, with the
source of the resulting 2-cell reassociated. -/
theorem rightFactor_pasteRight (t : RightLift f h) (s : RightLift g t.lift)
    (d : X ⟶ D) (k : X ⟶ C) :
    rightFactor (pasteRight t s) d k =
      (Iso.homCongr (α_ k g f) (Iso.refl (d ≫ h))) ∘
        rightFactor t d (k ≫ g) ∘ rightFactor s d k := by
  refine funext fun (β : k ⟶ d ≫ s.lift) ↦ ?_
  simp only [Function.comp, Iso.homCongr_apply, Iso.refl_hom, rightFactor,
    RightLift.whisker_counit, pasteRight_lift, pasteRight_counit]
  bicategory

/-- Elements 2.4.1. Given an absolute right lift of h through f, the
candidate lift through g is absolute iff the paste is absolute. -/
theorem isAbsKan_iff_pasteRight {t : RightLift f h} (H : RightLift.IsAbsKan t)
    (s : RightLift g t.lift) :
    Nonempty (RightLift.IsAbsKan s) ↔ Nonempty (RightLift.IsAbsKan (pasteRight t s)) := by
  rw [isAbsKan_iff_bijective_rightFactor, isAbsKan_iff_bijective_rightFactor]
  refine forall_congr' fun X ↦ forall_congr' fun d ↦ forall_congr' fun k ↦ ?_
  have ht := (isAbsKan_iff_bijective_rightFactor t).mp ⟨H⟩ X d (k ≫ g)
  rw [rightFactor_pasteRight]
  exact (ht.of_comp_iff' _).symm.trans ((Equiv.bijective _).of_comp_iff' _).symm

/-- Paste two left lift diagrams through the composite arrow. -/
def pasteLeft (t : LeftLift f h) (s : LeftLift g t.lift) : LeftLift (g ≫ f) h :=
  .mk s.lift (t.unit ≫ s.unit ▷ f ≫ (α_ s.lift g f).hom)

@[simp] theorem pasteLeft_lift (t : LeftLift f h) (s : LeftLift g t.lift) :
    (pasteLeft t s).lift = s.lift := rfl

@[simp] theorem pasteLeft_unit (t : LeftLift f h) (s : LeftLift g t.lift) :
    (pasteLeft t s).unit = t.unit ≫ s.unit ▷ f ≫ (α_ s.lift g f).hom := rfl

/-- The pasted left factorization map is the composite, with the
target of the resulting 2-cell reassociated. -/
theorem leftFactor_pasteLeft (t : LeftLift f h) (s : LeftLift g t.lift)
    (d : X ⟶ D) (k : X ⟶ C) :
    leftFactor (pasteLeft t s) d k =
      (Iso.homCongr (Iso.refl (d ≫ h)) (α_ k g f)) ∘
        leftFactor t d (k ≫ g) ∘ leftFactor s d k := by
  refine funext fun (β : d ≫ s.lift ⟶ k) ↦ ?_
  simp only [Function.comp, Iso.homCongr_apply, Iso.refl_inv, leftFactor,
    LeftLift.whisker_unit, pasteLeft_lift, pasteLeft_unit]
  bicategory

/-- Left dual of Elements 2.4.1. Given an absolute left lift of h through
f, the candidate lift through g is absolute iff the paste is absolute. -/
theorem isAbsKan_iff_pasteLeft {t : LeftLift f h} (H : LeftLift.IsAbsKan t)
    (s : LeftLift g t.lift) :
    Nonempty (LeftLift.IsAbsKan s) ↔ Nonempty (LeftLift.IsAbsKan (pasteLeft t s)) := by
  rw [isAbsKan_iff_bijective_leftFactor, isAbsKan_iff_bijective_leftFactor]
  refine forall_congr' fun X ↦ forall_congr' fun d ↦ forall_congr' fun k ↦ ?_
  have ht := (isAbsKan_iff_bijective_leftFactor t).mp ⟨H⟩ X d (k ≫ g)
  rw [leftFactor_pasteLeft]
  exact (ht.of_comp_iff' _).symm.trans ((Equiv.bijective _).of_comp_iff' _).symm

end LeanFormalizations.InfinityCosmos.AbsoluteLifting
