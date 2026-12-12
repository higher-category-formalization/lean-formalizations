module

public import LeanFormalizations.InfinityCosmos.DiagramLimits
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Isomorphisms of absolute lifting diagrams

Riehl–Verity, *Elements of ∞-Category Theory*, Exercise 2.3.vi.
Changing the three sides of a lifting diagram by isomorphisms acts
by equivalences on the source and target of every factorization map.
Fixing the diagonal gives invariance of family limits and colimits
under isomorphisms of both the diagram and its summit.

The constructions use Mathlib's
[right and left Kan lifting interfaces](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L144-L329)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno),
[interchange](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L113-L116)
and [whiskering of 2-isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L225-L235)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno), and
[transport of morphisms by isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean#L39-L51)
by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory
open scoped Simplicial

universe u v w

namespace LeanFormalizations.InfinityCosmos

namespace AbsoluteLifting

variable {K : Type u} [Bicategory.{w, v} K] {A B C X : K}
    {r r' : C ⟶ B} {f f' : B ⟶ A} {g g' : C ⟶ A}
    (θ : r' ≅ r) (φ : f' ≅ f) (ψ : g ≅ g')

/-- Paste the three side isomorphisms around the given right lifting cell. -/
def transportRight (ρ : r ≫ f ⟶ g) : r' ≫ f' ⟶ g' :=
  θ.hom ▷ f' ≫ r ◁ φ.hom ≫ ρ ≫ ψ.hom

/-- Paste the inverse isomorphisms in reverse order around a left lifting cell. -/
def transportLeft (η : g ⟶ r ≫ f) : g' ⟶ r' ≫ f' :=
  ψ.inv ≫ η ≫ r ◁ φ.inv ≫ θ.inv ▷ f'

/-- The change of sides acts on both hom sets of the right factorization map. -/
theorem rightFactor_transport (ρ : r ≫ f ⟶ g) (h : X ⟶ C) (k : X ⟶ B) :
    rightFactor (RightLift.mk r' (transportRight θ φ ψ ρ)) h k =
      (Iso.homCongr (whiskerLeftIso k φ).symm (whiskerLeftIso h ψ)) ∘
        rightFactor (RightLift.mk r ρ) h k ∘
        (Iso.homCongr (Iso.refl k) (whiskerLeftIso h θ)) := by
  refine funext fun (β : k ⟶ h ≫ r') ↦ ?_
  change β ▷ f' ≫ (α_ h r' f').hom ≫ h ◁ (θ.hom ▷ f' ≫ r ◁ φ.hom ≫ ρ ≫ ψ.hom) =
    k ◁ φ.hom ≫ ((𝟙 k ≫ β ≫ h ◁ θ.hom) ▷ f ≫ (α_ h r f).hom ≫ h ◁ ρ) ≫ h ◁ ψ.hom
  calc
    _ = ((β ≫ h ◁ θ.hom) ▷ f' ≫ (h ≫ r) ◁ φ.hom) ≫
        (α_ h r f).hom ≫ h ◁ ρ ≫ h ◁ ψ.hom := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The change of sides acts on both hom sets of the left factorization map. -/
theorem leftFactor_transport (η : g ⟶ r ≫ f) (h : X ⟶ C) (k : X ⟶ B) :
    leftFactor (LeftLift.mk r' (transportLeft θ φ ψ η)) h k =
      (Iso.homCongr (whiskerLeftIso h ψ) (whiskerLeftIso k φ).symm) ∘
        leftFactor (LeftLift.mk r η) h k ∘
        (Iso.homCongr (whiskerLeftIso h θ) (Iso.refl k)) := by
  refine funext fun (β : h ≫ r' ⟶ k) ↦ ?_
  change (h ◁ (ψ.inv ≫ η ≫ r ◁ φ.inv ≫ θ.inv ▷ f') ≫ (α_ h r' f').inv) ≫ β ▷ f' =
    h ◁ ψ.inv ≫ ((h ◁ η ≫ (α_ h r f).inv) ≫ (h ◁ θ.inv ≫ β ≫ 𝟙 k) ▷ f) ≫ k ◁ φ.inv
  calc
    _ = h ◁ ψ.inv ≫ h ◁ η ≫ (α_ h r f).inv ≫
        ((h ≫ r) ◁ φ.inv ≫ (h ◁ θ.inv ≫ β) ▷ f') := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Elements 2.3.vi. Isomorphic diagrams have equivalent absolute right lifting properties. -/
theorem isAbsKan_transportRight_iff (ρ : r ≫ f ⟶ g) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk r' (transportRight θ φ ψ ρ))) ↔
      Nonempty (RightLift.IsAbsKan (RightLift.mk r ρ)) := by
  rw [isAbsKan_iff_bijective_rightFactor, isAbsKan_iff_bijective_rightFactor]
  refine forall_congr' fun X ↦ forall_congr' fun h ↦ forall_congr' fun k ↦ ?_
  rw [rightFactor_transport]
  exact ((Equiv.bijective _).of_comp_iff' _).trans
    (Function.Bijective.of_comp_iff _ (Equiv.bijective _))

/-- The left lifting version of Elements 2.3.vi. -/
theorem isAbsKan_transportLeft_iff (η : g ⟶ r ≫ f) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk r' (transportLeft θ φ ψ η))) ↔
      Nonempty (LeftLift.IsAbsKan (LeftLift.mk r η)) := by
  rw [isAbsKan_iff_bijective_leftFactor, isAbsKan_iff_bijective_leftFactor]
  refine forall_congr' fun X ↦ forall_congr' fun h ↦ forall_congr' fun k ↦ ?_
  rw [leftFactor_transport]
  exact ((Equiv.bijective _).of_comp_iff' _).trans
    (Function.Bijective.of_comp_iff _ (Equiv.bijective _))

end AbsoluteLifting

namespace DiagramLimits

open HomotopyTwoCategory AbsoluteLifting

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {K : InfinityCosmos C} {J : SSet.{v}} {A : C} {D : HomotopyTwoCategory C}
    {d d' : D ⟶ diagrams K J A} {s s' : D ⟶ of A} (θ : s' ≅ s) (ψ : d ≅ d')

/-- Transport a limit cone along isomorphisms of the summit and family. -/
theorem isLimit_transport_iff (ρ : s ≫ constant K J A ⟶ d) :
    IsLimit K J A d' s' (θ.hom ▷ constant K J A ≫ ρ ≫ ψ.hom) ↔ IsLimit K J A d s ρ := by
  simpa only [IsLimit, transportRight, Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    using isAbsKan_transportRight_iff θ (Iso.refl (constant K J A)) ψ ρ

/-- Transport a colimit cocone along isomorphisms of the summit and family. -/
theorem isColimit_transport_iff (η : d ⟶ s ≫ constant K J A) :
    IsColimit K J A d' s' (ψ.inv ≫ η ≫ θ.inv ▷ constant K J A) ↔ IsColimit K J A d s η := by
  simpa only [IsColimit, transportLeft, Iso.refl_inv, whiskerLeft_id, Category.id_comp]
    using isAbsKan_transportLeft_iff θ (Iso.refl (constant K J A)) ψ η

include ψ in
/-- Existence of a limit is invariant under isomorphism of families. -/
theorem hasLimit_iff_of_iso : HasLimit K J A d' ↔ HasLimit K J A d := by
  constructor
  · rintro ⟨s, ρ, H⟩
    exact ⟨s, _, (isLimit_transport_iff (Iso.refl s) ψ.symm ρ).mpr H⟩
  · rintro ⟨s, ρ, H⟩
    exact ⟨s, _, (isLimit_transport_iff (Iso.refl s) ψ ρ).mpr H⟩

include ψ in
/-- Existence of a colimit is invariant under isomorphism of families. -/
theorem hasColimit_iff_of_iso : HasColimit K J A d' ↔ HasColimit K J A d := by
  constructor
  · rintro ⟨s, η, H⟩
    exact ⟨s, _, (isColimit_transport_iff (Iso.refl s) ψ.symm η).mpr H⟩
  · rintro ⟨s, η, H⟩
    exact ⟨s, _, (isColimit_transport_iff (Iso.refl s) ψ η).mpr H⟩

end DiagramLimits

end LeanFormalizations.InfinityCosmos
