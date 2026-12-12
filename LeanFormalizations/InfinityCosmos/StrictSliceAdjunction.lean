module

public import LeanFormalizations.InfinityCosmos.StrictSlice
public import LeanFormalizations.InfinityCosmos.StrictRightAdjointRightInverse

/-!
# Adjunctions over the base in the strict slice

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma B.4.5.
The strictified adjunction gives an actual adjunction in the strict
slice of the homotopy 2-category on the chosen isofibrations. This
slice is the target of the comparison of Proposition 3.6.2. Lifting to
the homotopy 2-category of the sliced ∞-cosmos requires further work.

The triangle and recovery arguments use Mathlib's
[`Bicategory/Adjunction/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L48-L96)
and its [strict image of an adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L388-L401)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions
are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos

noncomputable section

namespace StrictSlice

open HomotopyTwoCategory

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
    {P : MorphismProperty D} {B A : D} {p : B ⟶ A}
    (hp : P p) (hi : P (𝟙 A)) (s : StrictRightAdjointRightInverse p)

/-- The canonical morphism to the identity projection. -/
def projection : mk p hp ⟶ mk (𝟙 A) hi :=
  homMk p (Strict.comp_id p)

/-- The chosen strict section as a morphism of the slice. -/
def right : mk (𝟙 A) hi ⟶ mk p hp :=
  homMk s.right s.isSection

theorem right_projection : right hp hi s ≫ projection hp hi = 𝟙 _ :=
  hom_ext s.isSection

/-- The adjunction in the strict slice, with both triangles inherited
from the strict right adjoint right inverse. -/
def adjunction : Bicategory.Adjunction (projection hp hi) (right hp hi s) where
  unit := ⟨s.adjunction.unit, s.unit_whiskerRight⟩
  counit := ⟨s.adjunction.counit, by erw [s.counit_eq, eqToHom_whiskerRight]⟩
  left_triangle := cell_ext s.adjunction.left_triangle
  right_triangle := cell_ext s.adjunction.right_triangle

theorem adjunction_counit :
    (adjunction hp hi s).counit = eqToHom (right_projection hp hi s) := by
  apply cell_ext
  rw [eqToHom_hom]
  exact s.counit_eq

theorem forget_adjunction :
    (forget P A).mapAdjunction (adjunction hp hi s) = s.adjunction := by
  apply Bicategory.Adjunction.ext
  · rw [StrictPseudofunctor.mapAdjunction_unit']
    exact (Category.id_comp _).trans (Category.comp_id s.adjunction.unit)
  · rw [StrictPseudofunctor.mapAdjunction_counit']
    exact (Category.id_comp _).trans (Category.comp_id s.adjunction.counit)

end StrictSlice

namespace HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
  {B A : C}

/-- The given isofibrations on the underlying category of the homotopy 2-category. -/
abbrev isofibrationProperty : MorphismProperty (HomotopyTwoCategory C) :=
  K.isofibrations

/-- The strict slice of the homotopy 2-category on the chosen isofibrations. -/
abbrev IsofibrationSlice (A : C) := StrictSlice (isofibrationProperty K) (of A)

/-- Forget the projection to the fixed base. -/
abbrev forgetSlice (A : C) : StrictPseudofunctor (IsofibrationSlice K A) (HomotopyTwoCategory C) :=
  StrictSlice.forget _ _

variable {p : B ⟶ A} (hp : K.isofibrations p)

/-- The chosen isofibration, viewed as an object over its codomain. -/
abbrev sliceObj : IsofibrationSlice K A :=
  StrictSlice.mk (ofHom p) hp

/-- The canonical morphism from an isofibration to the identity over its base. -/
abbrev sliceProjection : sliceObj K hp ⟶ sliceObj K (K.isofibration_of_isIso (𝟙 A)) :=
  StrictSlice.projection hp (K.isofibration_of_isIso (𝟙 A))

/-- The strictified right adjoint as an arrow over the base. -/
abbrev sliceRight (s : StrictRightAdjointRightInverse (ofHom p)) :
    sliceObj K (K.isofibration_of_isIso (𝟙 A)) ⟶ sliceObj K hp :=
  StrictSlice.right hp (K.isofibration_of_isIso (𝟙 A)) s

/-- The specified adjunction with invertible counit gives one in the strict slice
of isofibrations. Its right adjoint is a section, and forgetting recovers the
adjunction transported along the lift of the specified counit. -/
theorem exists_strictSliceAdjunction {g : of A ⟶ of B}
    (adj : Bicategory.Adjunction (ofHom p) g) [IsIso adj.counit] :
    ∃ (s : StrictRightAdjointRightInverse (ofHom p)) (β : g ≅ s.right)
      (a : Bicategory.Adjunction (sliceProjection K hp) (sliceRight K hp s))
      (h : sliceRight K hp s ≫ sliceProjection K hp = 𝟙 _),
      whiskerRightIso β (ofHom p) ≪≫ eqToIso s.isSection = asIso adj.counit ∧
      a.counit = eqToHom h ∧
      (forgetSlice K A).map₂ a.unit = adj.unit ≫ ofHom p ◁ β.hom ∧
      (forgetSlice K A).map₂ a.counit = eqToHom s.isSection ∧
      (forgetSlice K A).mapAdjunction a = s.adjunction ∧
      s.adjunction = transportRightAdjoint adj β.symm := by
  obtain ⟨s, β, hβ, ht, hu⟩ := exists_strictRightAdjointRightInverse K hp adj
  have hi := K.isofibration_of_isIso (𝟙 A)
  exact ⟨s, β, StrictSlice.adjunction hp hi s, StrictSlice.right_projection hp hi s,
    hβ, StrictSlice.adjunction_counit hp hi s, hu, s.counit_eq,
    StrictSlice.forget_adjunction hp hi s, ht⟩

end HomotopyTwoCategory

end

end LeanFormalizations.InfinityCosmos
