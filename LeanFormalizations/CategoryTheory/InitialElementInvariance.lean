module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Uniqueness and repleteness of initial elements

Riehl–Verity, Elements of ∞-Category Theory, Lemma 2.2.3.
Both elements are supplied as left adjoints to the same chosen terminal
arrow. The constructions work for any fixed right adjoint arrow, hence in
particular in the homotopy 2-category of an ∞-cosmos.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace LeanFormalizations.CategoryTheory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  {a t : B} {terminal : a ⟶ t} {i j : t ⟶ a}

/-- The conjugate of the identity of the fixed right adjoint gives an
isomorphism between the two actual supplied initial elements. -/
def initialElementComparison (ai : i ⊣ terminal) (aj : j ⊣ terminal) : i ≅ j :=
  (conjugateIsoEquiv aj ai).symm (Iso.refl terminal)

/-- The comparison is not an arbitrary chosen isomorphism: its mate under
the supplied adjunctions is the actual identity of the common right adjoint. -/
theorem initialElementComparison_conjugate (ai : i ⊣ terminal)
    (aj : j ⊣ terminal) :
    conjugateIsoEquiv aj ai (initialElementComparison ai aj) = Iso.refl terminal :=
  (conjugateIsoEquiv aj ai).apply_symm_apply _

/-- The supplied isomorphism of initial-element arrows transports the given
adjunction without changing the common right adjoint. -/
def transportInitialElement (ai : i ⊣ terminal) (e : i ≅ j) : j ⊣ terminal where
  unit := ai.unit ≫ e.hom ▷ terminal
  counit := terminal ◁ e.inv ≫ ai.counit
  left_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ ai.unit ▷ j ⊗≫
          (e.hom ▷ (terminal ≫ j) ≫ j ◁ (terminal ◁ e.inv)) ⊗≫
          j ◁ ai.counit ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (ai.unit ▷ j ≫ (i ≫ terminal) ◁ e.inv) ⊗≫
          e.hom ▷ (terminal ≫ i) ⊗≫ j ◁ ai.counit ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange e.hom (terminal ◁ e.inv)]
        bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 t) ◁ e.inv ⊗≫ ai.unit ▷ i ⊗≫
          (e.hom ▷ (terminal ≫ i) ≫ j ◁ ai.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange ai.unit e.inv]
        bicategory
      _ = (𝟙 t) ◁ e.inv ⊗≫ leftZigzag ai.unit ai.counit ⊗≫
          e.hom ▷ (𝟙 a) := by
        rw [← whisker_exchange e.hom ai.counit]
        bicategory
      _ = _ := by
        rw [ai.left_triangle]
        calc
          _ = (λ_ j).hom ≫ e.inv ≫ e.hom ≫ (ρ_ j).inv := by bicategory
          _ = _ := by simp
  right_triangle := by
    calc
      _ = terminal ◁ ai.unit ⊗≫
          terminal ◁ ((e.hom ≫ e.inv) ▷ terminal) ⊗≫
          ai.counit ▷ terminal := by
        bicategory
      _ = rightZigzag ai.unit ai.counit := by
        rw [e.hom_inv_id]
        bicategory
      _ = _ := ai.right_triangle

/-- Two elements with adjunction witnesses for the same terminal arrow
are isomorphic as objects of the appropriate hom category. -/
theorem initialElements_nonemptyIso (hi : Nonempty (i ⊣ terminal))
    (hj : Nonempty (j ⊣ terminal)) : Nonempty (i ≅ j) := by
  obtain ⟨ai⟩ := hi
  obtain ⟨aj⟩ := hj
  exact ⟨initialElementComparison ai aj⟩

/-- Repleteness for the actual supplied isomorphism of elements. -/
theorem initialElement_iff_ofIso (e : i ≅ j) :
    Nonempty (i ⊣ terminal) ↔ Nonempty (j ⊣ terminal) := by
  constructor
  · rintro ⟨ai⟩
    exact ⟨transportInitialElement ai e⟩
  · rintro ⟨aj⟩
    exact ⟨transportInitialElement aj e.symm⟩

end LeanFormalizations.CategoryTheory

end
