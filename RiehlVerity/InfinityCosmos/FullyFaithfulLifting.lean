module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingRestriction
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Absolute liftings and fully faithful postcomposition

Riehl–Verity, [*Elements of ∞-Category Theory*, Exercise 2.3.v](https://math.jhu.edu/~eriehl/elements.pdf#page=72).
In any bicategory, the identity of the source gives an absolute right lift and
an absolute left lift of a 1-cell through itself exactly when postcomposition
by that 1-cell is fully faithful on every hom category. In the homotopy
2-category of an ∞-cosmos these are the homotopy categories of the enriched functor spaces.

We use Mathlib's [postcomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L480)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno), the
[left lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L174-L234)
and [right lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L342-L402)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno), the
[transport of morphisms by isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean#L39-L51)
by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov), the
[bijectivity criterion for full faithfulness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L237-L242)
from Kim Morrison's module (copyright (c) 2018 Kim Morrison), and
[cancellation of a bijective precomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Basic.lean#L351-L353)
by Johannes Hölzl and Mario Carneiro (copyright (c) 2016 Johannes Hölzl).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.FullyFaithfulLifting

open AbsoluteLifting

variable {K : Type u} [Bicategory.{w, v} K] {A B X : K}

/-- The identity candidate for a right lift of `f` through itself. -/
def identityRightLift (f : A ⟶ B) : RightLift f f :=
  .mk (𝟙 A) (λ_ f).hom

/-- The identity candidate for a left lift of `f` through itself. -/
def identityLeftLift (f : A ⟶ B) : LeftLift f f :=
  .mk (𝟙 A) (λ_ f).inv

/-- The right factorization map first removes the identity from the target of the test
cell, then applies the actual postcomposition functor. -/
theorem rightFactor_identityRightLift (f : A ⟶ B) (h k : X ⟶ A) :
    rightFactor (identityRightLift f) h k =
      (postcomp X f).map ∘ Iso.homCongr (Iso.refl k) (ρ_ h) := by
  refine funext fun (β : k ⟶ h ≫ 𝟙 A) ↦ ?_
  change β ▷ f ≫ ((α_ h (𝟙 A) f).hom ≫ h ◁ (λ_ f).hom) =
    (𝟙 k ≫ β ≫ (ρ_ h).hom) ▷ f
  rw [triangle, Category.id_comp, comp_whiskerRight]

/-- The left factorization map first removes the identity from the source of the test
cell, then applies the actual postcomposition functor. -/
theorem leftFactor_identityLeftLift (f : A ⟶ B) (h k : X ⟶ A) :
    leftFactor (identityLeftLift f) h k =
      (postcomp X f).map ∘ Iso.homCongr (ρ_ h) (Iso.refl k) := by
  refine funext fun (β : h ≫ 𝟙 A ⟶ k) ↦ ?_
  change (h ◁ (λ_ f).inv ≫ (α_ h (𝟙 A) f).inv) ≫ β ▷ f =
    ((ρ_ h).inv ≫ β ≫ 𝟙 k) ▷ f
  rw [triangle_assoc_comp_left_inv, Category.comp_id, comp_whiskerRight]

/-- The identity gives an absolute right lift of `f` through itself exactly when
postcomposition by `f` is fully faithful at every parameter. -/
theorem isAbsKan_identityRightLift_iff_fullyFaithful (f : A ⟶ B) :
    Nonempty (RightLift.IsAbsKan (identityRightLift f)) ↔
      ∀ X : K, Nonempty (postcomp X f).FullyFaithful := by
  rw [isAbsKan_iff_bijective_rightFactor]
  refine forall_congr' fun X ↦ ?_
  rw [Functor.FullyFaithful.nonempty_iff_map_bijective, forall_comm]
  refine forall_congr' fun h ↦ forall_congr' fun k ↦ ?_
  rw [rightFactor_identityRightLift]
  exact Function.Bijective.of_comp_iff _ (Equiv.bijective _)

/-- The identity gives an absolute left lift of `f` through itself exactly when
postcomposition by `f` is fully faithful at every parameter. -/
theorem isAbsKan_identityLeftLift_iff_fullyFaithful (f : A ⟶ B) :
    Nonempty (LeftLift.IsAbsKan (identityLeftLift f)) ↔
      ∀ X : K, Nonempty (postcomp X f).FullyFaithful := by
  rw [isAbsKan_iff_bijective_leftFactor]
  refine forall_congr' fun X ↦ ?_
  rw [Functor.FullyFaithful.nonempty_iff_map_bijective]
  refine forall_congr' fun h ↦ forall_congr' fun k ↦ ?_
  rw [leftFactor_identityLeftLift]
  exact Function.Bijective.of_comp_iff _ (Equiv.bijective _)

/-- The two identity candidates for a lift of `f` through itself are absolute
under the same condition. -/
theorem isAbsKan_identityRightLift_iff_identityLeftLift (f : A ⟶ B) :
    Nonempty (RightLift.IsAbsKan (identityRightLift f)) ↔
      Nonempty (LeftLift.IsAbsKan (identityLeftLift f)) :=
  (isAbsKan_identityRightLift_iff_fullyFaithful f).trans
    (isAbsKan_identityLeftLift_iff_fullyFaithful f).symm

end LeanFormalizations.InfinityCosmos.FullyFaithfulLifting
