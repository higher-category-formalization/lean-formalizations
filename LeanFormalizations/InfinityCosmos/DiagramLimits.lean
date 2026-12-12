module

public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction
public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingRestriction
public import LeanFormalizations.InfinityCosmos.SimplicialCotensorAction

/-!
# Limits and colimits of families of diagrams

Riehl–Verity, *Elements of ∞-Category Theory*, Definitions 2.3.1,
2.3.2, 2.3.8 and Remark 2.3.9, for simplicial set shapes. Use the
chosen cotensor and its diagonal in the homotopy 2-category. Restricting
the adjunction of the diagonal gives explicit universal cones and
cocones on arbitrary families. The converse tests the identity family
on the whole diagram object.

The constructions use Mathlib's
[right and left Kan lifting interfaces](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L144-L329)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno),
[whiskering of 2-isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L225-L235)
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

noncomputable section

namespace AbsoluteLifting

open AbsoluteLiftingAdjunction

variable {K : Type u} [Bicategory.{w, v} K] {A B D : K} {f : B ⟶ A} {r : A ⟶ B}

/-- Restrict an adjunction counit to a family and remove the identity
from the target by the right unitor. -/
def rightOfAdjunction (a : Bicategory.Adjunction f r) (d : D ⟶ A) :
    RightLift.IsAbsKan (RightLift.mk (d ≫ r)
      ((α_ d r f).hom ≫ d ◁ a.counit ≫ (ρ_ d).hom)) := by
  apply Classical.choice
  rw [isAbsKan_iff_bijective_rightFactor]
  intro X h k
  let t := (RightLift.mk r a.counit).whisker d
  have ht := (isAbsKan_iff_bijective_rightFactor t).mp
    ⟨restrictRight (isAbsoluteRightKanLift a) d⟩ X h k
  let E := Iso.homCongr (Iso.refl (k ≫ f)) (whiskerLeftIso h (ρ_ d))
  refine (congrArg Function.Bijective ?_).mpr (E.bijective.comp ht)
  refine funext fun (β : k ⟶ h ≫ d ≫ r) ↦ ?_
  change β ▷ f ≫ (α_ h (d ≫ r) f).hom ≫
      h ◁ ((α_ d r f).hom ≫ d ◁ a.counit ≫ (ρ_ d).hom) =
    𝟙 _ ≫ (β ▷ f ≫ (α_ h (d ≫ r) f).hom ≫
      h ◁ ((α_ d r f).hom ≫ d ◁ a.counit)) ≫ h ◁ (ρ_ d).hom
  simp

/-- Restrict an adjunction unit to a family and remove the identity
from the source by the inverse right unitor. -/
def leftOfAdjunction (a : Bicategory.Adjunction f r) (d : D ⟶ B) :
    LeftLift.IsAbsKan (LeftLift.mk (d ≫ f)
      ((ρ_ d).inv ≫ d ◁ a.unit ≫ (α_ d f r).inv)) := by
  apply Classical.choice
  rw [isAbsKan_iff_bijective_leftFactor]
  intro X h k
  let t := (LeftLift.mk f a.unit).whisker d
  have ht := (isAbsKan_iff_bijective_leftFactor t).mp
    ⟨restrictLeft a.isAbsoluteLeftKanLift d⟩ X h k
  let E := Iso.homCongr (whiskerLeftIso h (ρ_ d)) (Iso.refl (k ≫ r))
  refine (congrArg Function.Bijective ?_).mpr (E.bijective.comp ht)
  refine funext fun (β : h ≫ d ≫ f ⟶ k) ↦ ?_
  change (h ◁ ((ρ_ d).inv ≫ d ◁ a.unit ≫ (α_ d f r).inv) ≫ (α_ h (d ≫ f) r).inv) ≫ β ▷ r =
    h ◁ (ρ_ d).inv ≫ ((h ◁ (d ◁ a.unit ≫ (α_ d f r).inv) ≫
      (α_ h (d ≫ f) r).inv) ≫ β ▷ r) ≫ 𝟙 _
  simp

end AbsoluteLifting

namespace DiagramLimits

open HomotopyTwoCategory AbsoluteLifting AbsoluteLiftingAdjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J : SSet.{v}) (A : C)

/-- The diagram object of Elements 2.3.1 for a simplicial set J. -/
abbrev diagrams : HomotopyTwoCategory C := of (K.cotensor J A).obj

/-- The constant diagram functor in the native homotopy 2-category. -/
abbrev constant : of A ⟶ diagrams K J A := ofHom (K.cotensor J A).diagonal

open MonoidalCategory in
/-- Evaluating a constant diagram gives the identity family on A. -/
theorem eval_constant :
    (K.cotensor J A).eval ≫ eHomWhiskerRight SSet.{v}
      (show A ⟶ (K.cotensor J A).obj from constant K J A) A =
        CartesianMonoidalCategory.toUnit J ≫ eId SSet.{v} A :=
  (K.cotensor J A).eval_diagonal

/-- Elements 2.3.2. The diagonal admits a right adjoint. -/
def HasLimitsOfShape : Prop :=
  ∃ r : diagrams K J A ⟶ of A, Nonempty (Bicategory.Adjunction (constant K J A) r)

/-- Elements 2.3.2. The diagonal admits a left adjoint. -/
def HasColimitsOfShape : Prop :=
  ∃ l : diagrams K J A ⟶ of A, Nonempty (Bicategory.Adjunction l (constant K J A))

variable {D : HomotopyTwoCategory C}

/-- Elements 2.3.8. The given cone exhibits a limit of the family d. -/
def IsLimit (d : D ⟶ diagrams K J A) (s : D ⟶ of A) (ρ : s ≫ constant K J A ⟶ d) : Prop :=
  Nonempty (RightLift.IsAbsKan (RightLift.mk s ρ))

/-- Elements 2.3.8. The given cocone exhibits a colimit of the family d. -/
def IsColimit (d : D ⟶ diagrams K J A) (s : D ⟶ of A) (η : d ⟶ s ≫ constant K J A) : Prop :=
  Nonempty (LeftLift.IsAbsKan (LeftLift.mk s η))

/-- Existence of a limit for a single parameterized family. -/
def HasLimit (d : D ⟶ diagrams K J A) : Prop :=
  ∃ (s : D ⟶ of A) (ρ : s ≫ constant K J A ⟶ d), IsLimit K J A d s ρ

/-- Existence of a colimit for a single parameterized family. -/
def HasColimit (d : D ⟶ diagrams K J A) : Prop :=
  ∃ (s : D ⟶ of A) (η : d ⟶ s ≫ constant K J A), IsColimit K J A d s η

variable {K J A} {r l : diagrams K J A ⟶ of A}

/-- Elements 2.3.9. The right adjoint computes the limit of each family,
with the restricted counit as cone. -/
theorem isLimit_of_adjunction (a : Bicategory.Adjunction (constant K J A) r)
    (d : D ⟶ diagrams K J A) :
    IsLimit K J A d (d ≫ r)
      ((α_ d r (constant K J A)).hom ≫ d ◁ a.counit ≫ (ρ_ d).hom) :=
  ⟨rightOfAdjunction a d⟩

/-- The left adjoint computes the colimit of each family, with the
restricted unit as cocone. -/
theorem isColimit_of_adjunction (a : Bicategory.Adjunction l (constant K J A))
    (d : D ⟶ diagrams K J A) :
    IsColimit K J A d (d ≫ l)
      ((ρ_ d).inv ≫ d ◁ a.unit ≫ (α_ d l (constant K J A)).inv) :=
  ⟨leftOfAdjunction a d⟩

/-- A limit of the identity family determines an adjunction with exactly
the given cone as counit. -/
theorem isLimit_id_iff (ρ : r ≫ constant K J A ⟶ 𝟙 (diagrams K J A)) :
    IsLimit K J A (𝟙 _) r ρ ↔
      ∃ a : Bicategory.Adjunction (constant K J A) r, a.counit = ρ :=
  (counit_iff_isAbsoluteRightLift ρ).symm

/-- A colimit of the identity family determines an adjunction with exactly
the given cocone as unit. -/
theorem isColimit_id_iff (η : 𝟙 (diagrams K J A) ⟶ l ≫ constant K J A) :
    IsColimit K J A (𝟙 _) l η ↔
      ∃ a : Bicategory.Adjunction l (constant K J A), a.unit = η :=
  (unit_iff_isAbsoluteLeftLift η).symm

variable (K J A)

/-- Having all J-shaped limits is detected by the identity family. -/
theorem hasLimitsOfShape_iff_id :
    HasLimitsOfShape K J A ↔ HasLimit K J A (𝟙 (diagrams K J A)) := by
  constructor
  · rintro ⟨r, ⟨a⟩⟩
    exact ⟨r, a.counit, (isLimit_id_iff _).mpr ⟨a, rfl⟩⟩
  · rintro ⟨r, ρ, h⟩
    obtain ⟨a, _⟩ := (isLimit_id_iff ρ).mp h
    exact ⟨r, ⟨a⟩⟩

/-- Having all J-shaped colimits is detected by the identity family. -/
theorem hasColimitsOfShape_iff_id :
    HasColimitsOfShape K J A ↔ HasColimit K J A (𝟙 (diagrams K J A)) := by
  constructor
  · rintro ⟨l, ⟨a⟩⟩
    exact ⟨l, a.unit, (isColimit_id_iff _).mpr ⟨a, rfl⟩⟩
  · rintro ⟨l, η, h⟩
    obtain ⟨a, _⟩ := (isColimit_id_iff η).mp h
    exact ⟨l, ⟨a⟩⟩

/-- Having all J-shaped limits is equivalent to having a limit for
every family with arbitrary domain. -/
theorem hasLimitsOfShape_iff :
    HasLimitsOfShape K J A ↔
      ∀ (D : HomotopyTwoCategory C) (d : D ⟶ diagrams K J A), HasLimit K J A d := by
  constructor
  · rintro ⟨r, ⟨a⟩⟩ D d
    exact ⟨d ≫ r, _, isLimit_of_adjunction a d⟩
  · exact fun H ↦ (hasLimitsOfShape_iff_id K J A).mpr (H _ (𝟙 _))

/-- Having all J-shaped colimits is equivalent to having a colimit for
every family with arbitrary domain. -/
theorem hasColimitsOfShape_iff :
    HasColimitsOfShape K J A ↔
      ∀ (D : HomotopyTwoCategory C) (d : D ⟶ diagrams K J A), HasColimit K J A d := by
  constructor
  · rintro ⟨l, ⟨a⟩⟩ D d
    exact ⟨d ≫ l, _, isColimit_of_adjunction a d⟩
  · exact fun H ↦ (hasColimitsOfShape_iff_id K J A).mpr (H _ (𝟙 _))

end DiagramLimits

end

end LeanFormalizations.InfinityCosmos
