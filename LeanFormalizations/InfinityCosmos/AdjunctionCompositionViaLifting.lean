module

public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction
public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingComposition

/-!
# Composition of adjunctions via absolute lifting

Riehl–Verity, *Elements of ∞-Category Theory* (2022), Exercise 2.4.iv
([printed p. 62](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Riehl-Verity-elements2.pdf#page=76)).
Apply the absolute-lifting pasting lemma (Lemma 2.4.1) to the two counit
triangles. The outer triangle lifts the identity; the inner triangle is
the restriction of the first adjunction's identity lift along the second
right adjoint, with the right-unitor normalization on its base.

The existing absolute-lift composition/restriction and fixed-counit
adjunction APIs supply all categorical structure. We use Mathlib's
[Bicategory Adjunction composition counit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno),
and [transport of morphisms by isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean)
by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

open AbsoluteLifting

noncomputable section

variable {D : Type u} [Bicategory.{w,v} D] {A B C X : D}
    {f : B ⟶ A} {r : A ⟶ B} {g : C ⟶ B} {s : B ⟶ C}

/-- The actual restriction of the counit triangle along `r`, with the base
normalized to `r` by the right unitor. -/
def restrictCounitLift (b : Bicategory.Adjunction g s) (r : A ⟶ B) :
    RightLift g r :=
  RightLift.mk (r ≫ s) ((α_ r s g).hom ≫ r ◁ b.counit ≫ (ρ_ r).hom)

/-- The normalized triangle is still absolute: its factorization function
differs from that of the restricted original triangle only by the whiskered
base unitor. -/
theorem restrictCounitLift_isAbsKan (b : Bicategory.Adjunction g s) (r : A ⟶ B) :
    Nonempty (RightLift.IsAbsKan (restrictCounitLift b r)) := by
  let t : RightLift g (r ≫ 𝟙 B) := (RightLift.mk s b.counit).whisker r
  have H : RightLift.IsAbsKan t := restrictRight (isAbsoluteRightKanLift b) r
  rw [isAbsKan_iff_bijective_rightFactor]
  intro X h k
  let E := Iso.homCongr (Iso.refl (k ≫ g)) (whiskerLeftIso h (ρ_ r))
  have he : rightFactor (restrictCounitLift b r) h k = E ∘ rightFactor t h k := by
    funext β
    change β ▷ g ≫ ((α_ h (r ≫ s) g).hom ≫
        h ◁ ((α_ r s g).hom ≫ r ◁ b.counit ≫ (ρ_ r).hom)) =
      𝟙 (k ≫ g) ≫ (β ▷ g ≫ ((α_ h (r ≫ s) g).hom ≫
        h ◁ ((α_ r s g).hom ≫ r ◁ b.counit))) ≫ h ◁ (ρ_ r).hom
    simp only [whiskerLeft_comp, Category.assoc, Category.id_comp]
    bicategory
  rw [he]
  exact E.bijective.comp ((isAbsKan_iff_bijective_rightFactor t).mp ⟨H⟩ X h k)

/-- Paste the second adjunction's identity lift and the normalized first
adjunction's restricted lift. -/
def pastedAdjunctionLift (a : Bicategory.Adjunction f r) (b : Bicategory.Adjunction g s) :
    RightLift (g ≫ f) (𝟙 A) :=
  pasteRight (RightLift.mk r a.counit) (restrictCounitLift b r)

/-- The pasted counit triangle is absolute by RV Lemma 2.4.1. -/
theorem pastedAdjunctionLift_isAbsKan (a : Bicategory.Adjunction f r)
    (b : Bicategory.Adjunction g s) :
    Nonempty (RightLift.IsAbsKan (pastedAdjunctionLift a b)) :=
  (isAbsKan_iff_pasteRight (isAbsoluteRightKanLift a) (restrictCounitLift b r)).mp
    (restrictCounitLift_isAbsKan b r)

/-- RV Exercise 2.4.iv: composition of adjunctions, proved by absolute-lift
pasting and reconstruction from the original pasted counit. -/
def compViaAbsoluteLifting (a : Bicategory.Adjunction f r)
    (b : Bicategory.Adjunction g s) : Bicategory.Adjunction (g ≫ f) (r ≫ s) := by
  have H : RightLift.IsAbsKan (pastedAdjunctionLift a b) := by
    apply Classical.choice
    exact pastedAdjunctionLift_isAbsKan a b
  exact adjunctionOfAbsoluteRightLift (pastedAdjunctionLift a b).counit
    (fun {Y} h ↦ @H Y h)

/-- This adjunction has precisely the original pasted counit, including the
non-strict coherence isomorphisms. -/
theorem compViaAbsoluteLifting_counit (a : Bicategory.Adjunction f r)
    (b : Bicategory.Adjunction g s) :
    (compViaAbsoluteLifting a b).counit =
      (α_ (r ≫ s) g f).inv ≫
        ((α_ r s g).hom ≫ r ◁ b.counit ≫ (ρ_ r).hom) ▷ f ≫ a.counit :=
  rfl

/-- The two methods give the same specified composite counit; this check
uses coherence only, after the absolute-lifting construction. -/
theorem compViaAbsoluteLifting_counit_eq_comp (a : Bicategory.Adjunction f r)
    (b : Bicategory.Adjunction g s) :
    (compViaAbsoluteLifting a b).counit = (b.comp a).counit := by
  rw [compViaAbsoluteLifting_counit, Bicategory.Adjunction.comp_counit,
    Bicategory.Adjunction.compCounit]
  bicategory

end

end LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

open CategoryTheory Bicategory
open LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

universe w' v' u'
section
variable {D' : Type u'} [Bicategory.{w',v'} D'] {A' B' C' : D'}
    {f' : B' ⟶ A'} {r' : A' ⟶ B'} {g' : C' ⟶ B'} {s' : B' ⟶ C'}
variable (a' : Bicategory.Adjunction f' r') (b' : Bicategory.Adjunction g' s')

example :
    (compViaAbsoluteLifting a' b').counit =
      (pastedAdjunctionLift a' b').counit := rfl

example :
    (compViaAbsoluteLifting a' b').counit = (b'.comp a').counit :=
  compViaAbsoluteLifting_counit_eq_comp a' b'

end
