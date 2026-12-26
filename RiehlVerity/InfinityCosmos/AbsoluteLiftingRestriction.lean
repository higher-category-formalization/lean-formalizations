module

public import Mathlib.CategoryTheory.Bicategory.Kan.IsKan
public import Mathlib.CategoryTheory.HomCongr
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Restriction of absolute lifting diagrams

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 2.3.5,
Lemma 2.3.6 and Exercise 2.3.ii. In any bicategory the factorization
maps for a lift are bijective at every parameter precisely when the
lift is absolute. Restricting twice gives the maps for the composite
parameter up to associators, which preserves bijectivity.

We use Mathlib's
[left lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L174-L234),
[right lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L342-L399),
[left Kan lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L144-L229)
and [right Kan lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L244-L329)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno) and the
[transport of morphisms by isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean#L39-L51)
by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.AbsoluteLifting

variable {K : Type u} [Bicategory.{w, v} K] {A B C D X : K} {f : B ⟶ A} {g : C ⟶ A}

/-- Paste a test cell with the unit of the restricted left lift. -/
def leftFactor (t : LeftLift f g) (h : X ⟶ C) (k : X ⟶ B) :
    (h ≫ t.lift ⟶ k) → (h ≫ g ⟶ k ≫ f) :=
  fun β ↦ (t.whisker h).unit ≫ β ▷ f

/-- Paste a test cell with the counit of the restricted right lift. -/
def rightFactor (t : RightLift f g) (h : X ⟶ C) (k : X ⟶ B) :
    (k ⟶ h ≫ t.lift) → (k ≫ f ⟶ h ≫ g) :=
  fun β ↦ β ▷ f ≫ (t.whisker h).counit

/-- Elements 2.3.5, left lifting diagrams. -/
theorem isAbsKan_iff_bijective_leftFactor (t : LeftLift f g) :
    Nonempty (LeftLift.IsAbsKan t) ↔
      ∀ (X : K) (h : X ⟶ C) (k : X ⟶ B), Function.Bijective (leftFactor t h k) := by
  constructor
  · rintro ⟨H⟩ X h k
    refine ⟨fun _ _ w ↦ (H h).hom_ext w, fun χ ↦ ?_⟩
    exact ⟨(H h).desc (.mk k χ), (H h).fac (.mk k χ)⟩
  · intro H
    refine ⟨fun {X} h ↦ LeftLift.IsKan.mk (fun s ↦ LeftLift.homMk
      ((H X h s.lift).surjective s.unit).choose
      ((H X h s.lift).surjective s.unit).choose_spec) ?_⟩
    intro s τ
    ext
    exact (H X h s.lift).injective
      ((LeftLift.w τ).trans ((H X h s.lift).surjective s.unit).choose_spec.symm)

/-- Elements 2.3.5, right lifting diagrams. -/
theorem isAbsKan_iff_bijective_rightFactor (t : RightLift f g) :
    Nonempty (RightLift.IsAbsKan t) ↔
      ∀ (X : K) (h : X ⟶ C) (k : X ⟶ B), Function.Bijective (rightFactor t h k) := by
  constructor
  · rintro ⟨H⟩ X h k
    refine ⟨fun _ _ w ↦ (H h).hom_ext w, fun χ ↦ ?_⟩
    exact ⟨(H h).desc (.mk k χ), (H h).fac (.mk k χ)⟩
  · intro H
    refine ⟨fun {X} h ↦ RightLift.IsKan.mk (fun s ↦ RightLift.homMk
      ((H X h s.lift).surjective s.counit).choose
      ((H X h s.lift).surjective s.counit).choose_spec) ?_⟩
    intro s τ
    ext
    exact (H X h s.lift).injective
      ((RightLift.w τ).trans ((H X h s.lift).surjective s.counit).choose_spec.symm)

/-- Reassociate the source of the test cell and of its left factorization. -/
theorem leftFactor_whisker (t : LeftLift f g) (c : D ⟶ C) (h : X ⟶ D) (k : X ⟶ B) :
    leftFactor (t.whisker c) h k =
      (Iso.homCongr (α_ h c g) (Iso.refl (k ≫ f))) ∘ leftFactor t (h ≫ c) k ∘
        (Iso.homCongr (α_ h c t.lift).symm (Iso.refl k)) := by
  refine funext fun (β : h ≫ c ≫ t.lift ⟶ k) ↦ ?_
  simp only [Function.comp, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    leftFactor, LeftLift.whisker_unit, LeftLift.whisker_lift]
  bicategory

/-- Reassociate the target of the test cell and of its right factorization. -/
theorem rightFactor_whisker (t : RightLift f g) (c : D ⟶ C) (h : X ⟶ D) (k : X ⟶ B) :
    rightFactor (t.whisker c) h k =
      (Iso.homCongr (Iso.refl (k ≫ f)) (α_ h c g)) ∘ rightFactor t (h ≫ c) k ∘
        (Iso.homCongr (Iso.refl k) (α_ h c t.lift).symm) := by
  refine funext fun (β : k ⟶ h ≫ c ≫ t.lift) ↦ ?_
  simp only [Function.comp, Iso.homCongr_apply, Iso.symm_hom, Iso.refl_inv,
    rightFactor, RightLift.whisker_counit, RightLift.whisker_lift]
  bicategory

/-- Elements 2.3.6, restriction of an absolute left lift along any arrow. -/
noncomputable def restrictLeft {t : LeftLift f g} (H : LeftLift.IsAbsKan t) (c : D ⟶ C) :
    LeftLift.IsAbsKan (t.whisker c) := by
  apply Classical.choice
  rw [isAbsKan_iff_bijective_leftFactor]
  intro X h k
  rw [leftFactor_whisker]
  exact (Equiv.bijective _).comp
    (((isAbsKan_iff_bijective_leftFactor t).mp ⟨H⟩ X (h ≫ c) k).comp (Equiv.bijective _))

/-- Elements 2.3.6, restriction of an absolute right lift along any arrow. -/
noncomputable def restrictRight {t : RightLift f g} (H : RightLift.IsAbsKan t) (c : D ⟶ C) :
    RightLift.IsAbsKan (t.whisker c) := by
  apply Classical.choice
  rw [isAbsKan_iff_bijective_rightFactor]
  intro X h k
  rw [rightFactor_whisker]
  exact (Equiv.bijective _).comp
    (((isAbsKan_iff_bijective_rightFactor t).mp ⟨H⟩ X (h ≫ c) k).comp (Equiv.bijective _))

end LeanFormalizations.InfinityCosmos.AbsoluteLifting
