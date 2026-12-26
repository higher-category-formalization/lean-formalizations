module

import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
RV A.1.6 and A.1.9, pinned 5 June 2025 edition, PDF 407–408.
Stock-only current consumer for the existing Shared #885 draft.
The old direct receipt already exercised the generic bijection and natural iso.
This additionally checks the original left-unit order and moving Bool points.
-/
open CategoryTheory MonoidalCategory MonoidalClosed

namespace RVA16A19Serial

noncomputable section

universe u v
section General
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [MonoidalClosed V]
local instance : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory

private def points (A B : V) :
    (𝟙_ V ⟶ (ihom A).obj B) ≃ (A ⟶ B) :=
  (curryHomEquiv' (X := A) (Y := B)).symm

private theorem original_unit_order (A B : V) (g : 𝟙_ V ⟶ (ihom A).obj B) :
    points A B g = ((λ_ A).inv ≫ (β_ (𝟙_ V) A).hom) ≫ uncurry g := by
  change (ρ_ A).inv ≫ uncurry g = _
  rw [CategoryTheory.leftUnitor_inv_braiding]

private theorem hom_point_formula (A B : V) (f : A ⟶ B) :
    (points A B).symm f = curry ((ρ_ A).hom ≫ f) := rfl

example (A B : V) (f : A ⟶ B) : points A B ((points A B).symm f) = f :=
  (points A B).apply_symm_apply f

example (A B : V) (g : 𝟙_ V ⟶ (ihom A).obj B) :
    (points A B).symm (points A B g) = g :=
  (points A B).symm_apply_apply g

private theorem curry_post {A B D : V} (f : A ⟶ B) (g : B ⟶ D) :
    curry' (f ≫ g) = curry' f ≫ (ihom A).map g := by
  change curry ((ρ_ A).hom ≫ (f ≫ g)) = curry ((ρ_ A).hom ≫ f) ≫ (ihom A).map g
  rw [← Category.assoc, curry_natural_right]

/-- Exponentiation by the actual terminal tensor unit, as a natural isomorphism. -/
example : ihom (𝟙_ V) ≅ 𝟭 V := (unitNatIso (C := V)).symm

example (B : V) : (unitNatIso (C := V)).symm.app B = unitIsoSelf B := rfl

private theorem unit_natural {B D : V} (f : B ⟶ D) :
    (ihom (𝟙_ V)).map f ≫ (unitNatIso (C := V)).inv.app D =
      (unitNatIso (C := V)).inv.app B ≫ f :=
  (unitNatIso (C := V)).inv.naturality f

end General

section MovingType

private def neg : Bool ⟶ Bool := TypeCat.ofHom Bool.not
private def zero : Bool ⟶ Bool := TypeCat.ofHom (fun _ => false)

/-- Read the genuine unit point of the internal hom at the two different arguments. -/
private theorem point_neg_false : (uncurry' (curry' neg)) false = true := by
  calc
    _ = neg false := congrArg (fun f : Bool ⟶ Bool => f false) (uncurry'_curry' neg)
    _ = true := rfl
private theorem point_neg_true : (uncurry' (curry' neg)) true = false := by
  calc
    _ = neg true := congrArg (fun f : Bool ⟶ Bool => f true) (uncurry'_curry' neg)
    _ = false := rfl

private theorem distinct_points : curry' neg ≠ curry' zero := by
  intro h
  have w := congrArg (fun k : 𝟙_ (Type) ⟶ (ihom Bool).obj Bool =>
    (uncurry' k) false) h
  simp only [uncurry'_curry'] at w
  change true = false at w
  cases w

example : (uncurry' (curry' neg)) false = true := point_neg_false

/-- The target morphism genuinely moves an actual unit point of the exponential. -/
private theorem moving_point :
    (uncurry' (curry' neg ≫ (ihom Bool).map neg)) false = false := by
  calc
    _ = (neg ≫ neg) false := congrArg (fun f : Bool ⟶ Bool => f false) (by
      rw [← curry_post neg neg, uncurry'_curry'])
    _ = false := rfl

private def etaB : Bool ⟶ (ihom (𝟙_ (Type))).obj Bool :=
  (unitNatIso (C := Type)).hom.app Bool
private def epsB : (ihom (𝟙_ (Type))).obj Bool ⟶ Bool :=
  (unitNatIso (C := Type)).inv.app Bool

private theorem readback (b : Bool) : epsB (etaB b) = b := by
  have h := congrArg (fun k : Bool ⟶ Bool => k b) ((unitNatIso (C := Type)).app Bool).hom_inv_id
  exact h

private theorem distinct_unit_labels : etaB false ≠ etaB true := by
  intro h
  have h' := congrArg (fun z => epsB z) h
  rw [readback, readback] at h'
  cases h'

private theorem move_unit (b : Bool) :
    (ihom (𝟙_ (Type))).map neg (etaB b) = etaB (!b) := by
  have h := congrArg (fun k : Bool ⟶ (ihom (𝟙_ (Type))).obj Bool => k b)
    ((unitNatIso (C := Type)).hom.naturality neg)
  exact h.symm

private theorem move_unit_readback :
    epsB ((ihom (𝟙_ (Type))).map neg (etaB false)) = true := by
  calc
    _ = epsB (etaB true) := congrArg (fun z => epsB z) (move_unit false)
    _ = true := readback true

end MovingType

#check MonoidalClosed.curryHomEquiv'
#check MonoidalClosed.curry'
#check MonoidalClosed.uncurry'
#check MonoidalClosed.unitNatIso
#check MonoidalClosed.unitIsoSelf
#print axioms MonoidalClosed.curryHomEquiv'
#print axioms MonoidalClosed.unitNatIso
#print axioms original_unit_order
#print axioms hom_point_formula
#print axioms curry_post
#print axioms unit_natural
#print axioms distinct_points
#print axioms moving_point
#print axioms readback
#print axioms distinct_unit_labels
#print axioms move_unit_readback

end
end RVA16A19Serial
