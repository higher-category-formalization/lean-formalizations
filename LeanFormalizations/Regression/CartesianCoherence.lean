module

import Mathlib.CategoryTheory.Monoidal.Types.Basic

/- Actual stock consumer for RV Exercise A.1.ii.  This file starts from
   finite products alone; no pre-existing monoidal or braided structure
   is assumed.  The printed associator and right-unit arrows are the
   inverses of Mathlib's forward conventions.  No new production API. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonoidalCategory

noncomputable section

namespace RVA1iiNative

universe u v

section Specified

variable {C : Type u} [Category.{v} C]

/-- The actual construction works with arbitrary specified product cones. -/
abbrev specified (T : LimitCone (Functor.empty.{0} C))
    (B : ∀ X Y : C, LimitCone (pair X Y)) : CartesianMonoidalCategory C :=
  CartesianMonoidalCategory.ofChosenFiniteProducts T B

end Specified

section FiniteProducts

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

local instance chosenCartesian : CartesianMonoidalCategory C :=
  CartesianMonoidalCategory.ofHasFiniteProducts

local instance chosenBraiding : BraidedCategory C :=
  BraidedCategory.ofCartesianMonoidalCategory

-- These are the actual structure supplied by the chosen product construction.
example : SymmetricCategory C := CartesianMonoidalCategory.toSymmetricCategory

example : IsTerminal (𝟙_ C) := CartesianMonoidalCategory.isTerminalTensorUnit

example (X Y : C) :
    IsLimit (BinaryFan.mk (fst X Y) (snd X Y)) :=
  CartesianMonoidalCategory.tensorProductIsBinaryProduct X Y

-- All four printed maps are the unique maps with their required projections.
theorem associator_printed (X Y Z : C) :
    (α_ X Y Z).inv =
      lift (lift (fst X (Y ⊗ Z)) (snd X (Y ⊗ Z) ≫ fst Y Z))
        (snd X (Y ⊗ Z) ≫ snd Y Z) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  · simp

theorem associator_other_direction (X Y Z : C) :
    (α_ X Y Z).hom =
      lift (fst (X ⊗ Y) Z ≫ fst X Y)
        (lift (fst (X ⊗ Y) Z ≫ snd X Y) (snd (X ⊗ Y) Z)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp

theorem leftUnitor_printed (X : C) : (λ_ X).hom = snd (𝟙_ C) X :=
  CartesianMonoidalCategory.leftUnitor_hom X

theorem rightUnitor_printed (X : C) :
    (ρ_ X).inv = lift (𝟙 X) (toUnit X) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem symmetry_printed (X Y : C) :
    (β_ X Y).hom = lift (snd X Y) (fst X Y) :=
  CartesianMonoidalCategory.lift_snd_fst.symm

-- Joint naturality of the actual cartesian tensor and its canonical isos.
theorem assoc_natural {X Y Z X' Y' Z' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ X' Y' Z').hom =
      (α_ X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  MonoidalCategory.associator_naturality f g h

theorem left_natural {X Y : C} (f : X ⟶ Y) :
    (𝟙_ C) ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f :=
  MonoidalCategory.leftUnitor_naturality f

theorem right_natural {X Y : C} (f : X ⟶ Y) :
    f ▷ (𝟙_ C) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f :=
  MonoidalCategory.rightUnitor_naturality f

theorem symmetry_natural {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (β_ X' Y').hom = (β_ X Y).hom ≫ (g ⊗ₘ f) :=
  BraidedCategory.braiding_naturality f g

-- Actual coherence (not a separately assumed monoidal class).
theorem pentagon_chosen (W X Y Z : C) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom :=
  MonoidalCategory.pentagon W X Y Z

theorem triangle_chosen (X Y : C) :
    (α_ X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y :=
  MonoidalCategory.triangle X Y

theorem hexagon_forward_chosen (X Y Z : C) :
    (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (β_ X Z).hom) :=
  BraidedCategory.hexagon_forward X Y Z

theorem hexagon_reverse_chosen (X Y Z : C) :
    (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((β_ X Z).hom ▷ Y) :=
  BraidedCategory.hexagon_reverse X Y Z

theorem double_swap_chosen (X Y : C) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  let _ : SymmetricCategory C := CartesianMonoidalCategory.toSymmetricCategory
  exact SymmetricCategory.symmetry X Y

-- The coherence maps are characterized by their projections, not arbitrary
-- structural choices: for the printed associator all three components force it.
theorem assoc_unique (X Y Z : C) (f : X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z)
    (h₁ : f ≫ fst _ _ ≫ fst _ _ = fst X (Y ⊗ Z))
    (h₂ : f ≫ fst _ _ ≫ snd _ _ = snd X (Y ⊗ Z) ≫ fst Y Z)
    (h₃ : f ≫ snd _ _ = snd X (Y ⊗ Z) ≫ snd Y Z) :
    f = (α_ X Y Z).inv := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simpa using h₁
    · simpa using h₂
  · simpa using h₃

end FiniteProducts

-- Concrete, non-constant controls use the existing chosen Type products.
theorem type_assoc_moves :
    (α_ Bool (Fin 3) (Fin 2)).inv (true, ((2 : Fin 3), (0 : Fin 2))) =
      ((true, (2 : Fin 3)), (0 : Fin 2)) :=
  CategoryTheory.associator_inv_apply

theorem type_left_unit :
    (λ_ (Fin 3)).hom (PUnit.unit, (2 : Fin 3)) = (2 : Fin 3) :=
  CategoryTheory.leftUnitor_hom_apply

theorem type_right_unit :
    (ρ_ (Fin 3)).inv (2 : Fin 3) = ((2 : Fin 3), PUnit.unit) :=
  CategoryTheory.rightUnitor_inv_apply

theorem type_swap_moves :
    (β_ Bool (Fin 3)).hom (true, (2 : Fin 3)) = ((2 : Fin 3), true) :=
  CategoryTheory.braiding_hom_apply

theorem type_swap_not_identity :
    (β_ Bool Bool).hom (true, false) ≠ (true, false) := by
  rw [CategoryTheory.braiding_hom_apply]
  intro h
  have hf : false = true := congrArg (fun p : Bool × Bool ↦ p.1) h
  cases hf

end RVA1iiNative

#check CartesianMonoidalCategory.ofChosenFiniteProducts
#check CartesianMonoidalCategory.ofHasFiniteProducts
#check CartesianMonoidalCategory.ofChosenFiniteProducts.pentagon
#check CartesianMonoidalCategory.ofChosenFiniteProducts.triangle
#check BraidedCategory.ofCartesianMonoidalCategory
#check CartesianMonoidalCategory.toSymmetricCategory
#check CartesianMonoidalCategory.associator_inv_fst_fst
#check CartesianMonoidalCategory.associator_inv_fst_snd
#check CartesianMonoidalCategory.associator_inv_snd
#check CartesianMonoidalCategory.leftUnitor_hom
#check CartesianMonoidalCategory.rightUnitor_inv_fst
#check CartesianMonoidalCategory.rightUnitor_inv_snd
#check CartesianMonoidalCategory.braiding_hom_fst
#check CartesianMonoidalCategory.braiding_hom_snd
#check CartesianMonoidalCategory.hom_ext
#check BraidedCategory.braiding_naturality
#check BraidedCategory.hexagon_forward
#check BraidedCategory.hexagon_reverse
#check SymmetricCategory.symmetry

#print axioms CartesianMonoidalCategory.ofChosenFiniteProducts
#print axioms CartesianMonoidalCategory.ofHasFiniteProducts
#print axioms CartesianMonoidalCategory.ofChosenFiniteProducts.pentagon
#print axioms CartesianMonoidalCategory.ofChosenFiniteProducts.triangle
#print axioms BraidedCategory.ofCartesianMonoidalCategory
#print axioms CartesianMonoidalCategory.toSymmetricCategory
#print axioms CartesianMonoidalCategory.associator_inv_fst_fst
#print axioms CartesianMonoidalCategory.associator_inv_fst_snd
#print axioms CartesianMonoidalCategory.associator_inv_snd
#print axioms CartesianMonoidalCategory.leftUnitor_hom
#print axioms CartesianMonoidalCategory.rightUnitor_inv_fst
#print axioms CartesianMonoidalCategory.rightUnitor_inv_snd
#print axioms CartesianMonoidalCategory.braiding_hom_fst
#print axioms CartesianMonoidalCategory.braiding_hom_snd
#print axioms CartesianMonoidalCategory.hom_ext
#print axioms BraidedCategory.braiding_naturality
#print axioms BraidedCategory.hexagon_forward
#print axioms BraidedCategory.hexagon_reverse
#print axioms SymmetricCategory.symmetry

#print axioms RVA1iiNative.specified
#print axioms RVA1iiNative.associator_printed
#print axioms RVA1iiNative.associator_other_direction
#print axioms RVA1iiNative.leftUnitor_printed
#print axioms RVA1iiNative.rightUnitor_printed
#print axioms RVA1iiNative.symmetry_printed
#print axioms RVA1iiNative.assoc_natural
#print axioms RVA1iiNative.left_natural
#print axioms RVA1iiNative.right_natural
#print axioms RVA1iiNative.symmetry_natural
#print axioms RVA1iiNative.pentagon_chosen
#print axioms RVA1iiNative.triangle_chosen
#print axioms RVA1iiNative.hexagon_forward_chosen
#print axioms RVA1iiNative.hexagon_reverse_chosen
#print axioms RVA1iiNative.double_swap_chosen
#print axioms RVA1iiNative.assoc_unique
#print axioms RVA1iiNative.type_assoc_moves
#print axioms RVA1iiNative.type_left_unit
#print axioms RVA1iiNative.type_right_unit
#print axioms RVA1iiNative.type_swap_moves
#print axioms RVA1iiNative.type_swap_not_identity
