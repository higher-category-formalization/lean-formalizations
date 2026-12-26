module

import LeanFormalizations.InfinityCosmos.CartesianClosedCurrying
import Mathlib.CategoryTheory.Monoidal.Closed.Types

open CategoryTheory Opposite MonoidalCategory BraidedCategory MonoidalClosed
open LeanFormalizations.CartesianClosedCurrying

universe u v

noncomputable section

namespace RVA12Regression

section Generic

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [MonoidalClosed V]

example : curriedTensor V ⊣₂ (internalHom (C := V)) :=
  internalHomAdjunction₂

example : (curriedTensor V).flip ⊣₂ (internalHom (C := V)) :=
  flippedParam

-- Both upper paths of the triangle are natural in every original variable.
example {a b b' c : V} (f : b ⟶ b') (h : a ⊗ b' ⟶ c) :
    leftPath a b c (a ◁ f ≫ h) =
      leftPath a b' c h ≫ (pre f).app c :=
  flippedParam.homEquiv_naturality_one f h

example {a a' b c : V} (f : a ⟶ a') (h : a' ⊗ b ⟶ c) :
    leftPath a b c (f ▷ b ≫ h) = f ≫ leftPath a' b c h :=
  flippedParam.homEquiv_naturality_two f h

example {a b c c' : V} (f : c ⟶ c') (h : a ⊗ b ⟶ c) :
    leftPath a b c' (h ≫ f) = leftPath a b c h ≫ (ihom b).map f :=
  flippedParam.homEquiv_naturality_three f h

example {a a' b c : V} (f : a ⟶ a') (h : a' ⊗ b ⟶ c) :
    rightPath a b c (f ▷ b ≫ h) =
      rightPath a' b c h ≫ (pre f).app c :=
  (internalHomAdjunction₂ (C := V)).homEquiv_naturality_one f h

example {a b b' c : V} (f : b ⟶ b') (h : a ⊗ b' ⟶ c) :
    rightPath a b c (a ◁ f ≫ h) = f ≫ rightPath a b' c h :=
  (internalHomAdjunction₂ (C := V)).homEquiv_naturality_two f h

example {a b c c' : V} (f : c ⟶ c') (h : a ⊗ b ⟶ c) :
    rightPath a b c' (h ≫ f) = rightPath a b c h ≫ (ihom a).map f :=
  (internalHomAdjunction₂ (C := V)).homEquiv_naturality_three f h

example {a a' b c : V} (f : a ⟶ a') (g : a' ⟶ (ihom b).obj c) :
    across a b c (f ≫ g) = across a' b c g ≫ (pre f).app c :=
  across_naturality_left f g

example {a b b' c : V} (f : b ⟶ b') (g : a ⟶ (ihom b').obj c) :
    across a b c (g ≫ (pre f).app c) = f ≫ across a b' c g :=
  across_naturality_right f g

example {a b c c' : V} (f : c ⟶ c') (g : a ⟶ (ihom b).obj c) :
    across a b c' (g ≫ (ihom b).map f) =
      across a b c g ≫ (ihom a).map f :=
  across_naturality_codomain f g

example (a b c : V) :
    (leftPath a b c).trans (across a b c) = rightPath a b c :=
  curryingTriangle a b c

end Generic

section Moving

private def sample : Bool ⊗ Fin 3 ⟶ Nat :=
  ↾fun p => (if p.1 then 10 else 0) + p.2.val

-- Explicit actual Type Hom receivers (not surrogate currying).
theorem movingLeftTrue :
    (TypeCat.Hom.hom (X := Fin 3) (Y := Nat)
      ((leftPath Bool (Fin 3) Nat sample : Bool ⟶ (Fin 3 ⟶ Nat)) true)).toFun
      (2 : Fin 3) = 12 := by
  rw [leftPath_apply]; rfl

theorem movingRightTrue :
    (TypeCat.Hom.hom (X := Bool) (Y := Nat)
      ((rightPath Bool (Fin 3) Nat sample : Fin 3 ⟶ (Bool ⟶ Nat)) (2 : Fin 3))).toFun
      true = 12 := by
  rfl

theorem movingAcrossTrue :
    (TypeCat.Hom.hom (X := Bool) (Y := Nat)
      ((across Bool (Fin 3) Nat (leftPath Bool (Fin 3) Nat sample) :
        Fin 3 ⟶ (Bool ⟶ Nat)) (2 : Fin 3))).toFun true = 12 := by
  change
    (TypeCat.Hom.hom (X := Bool) (Y := Nat)
      ((rightPath Bool (Fin 3) Nat
        ((leftPath Bool (Fin 3) Nat).symm (leftPath Bool (Fin 3) Nat sample)) :
          Fin 3 ⟶ (Bool ⟶ Nat)) (2 : Fin 3))).toFun true = 12
  rw [Equiv.symm_apply_apply]; rfl

theorem movingLeftFalse :
    (TypeCat.Hom.hom (X := Fin 3) (Y := Nat)
      ((leftPath Bool (Fin 3) Nat sample : Bool ⟶ (Fin 3 ⟶ Nat)) false)).toFun
      (2 : Fin 3) = 2 := by
  rw [leftPath_apply]; rfl

end Moving

end RVA12Regression

#check CategoryTheory.MonoidalClosed.internalHomAdjunction₂
#check CategoryTheory.BraidedCategory.ofCartesianMonoidalCategory
#check CategoryTheory.BraidedCategory.curriedBraidingNatIso
#check CategoryTheory.BraidedCategory.tensorLeftIsoTensorRight
#check CategoryTheory.Adjunction.ofNatIsoLeft
#check CategoryTheory.Adjunction.homEquiv_ofNatIsoLeft_apply
#check CategoryTheory.ParametrizedAdjunction.mk'
#check CategoryTheory.ParametrizedAdjunction.homEquiv_naturality_one
#check CategoryTheory.ParametrizedAdjunction.homEquiv_naturality_two
#check CategoryTheory.ParametrizedAdjunction.homEquiv_naturality_three
#check CategoryTheory.ParametrizedAdjunction.homEquiv_symm_naturality_one
#check CategoryTheory.ParametrizedAdjunction.homEquiv_symm_naturality_two
#check CategoryTheory.ParametrizedAdjunction.homEquiv_symm_naturality_three
#check LeanFormalizations.CartesianClosedCurrying.rightTensorAdj
#check LeanFormalizations.CartesianClosedCurrying.leftPath
#check LeanFormalizations.CartesianClosedCurrying.rightPath
#check LeanFormalizations.CartesianClosedCurrying.leftPath_apply
#check LeanFormalizations.CartesianClosedCurrying.flippedParam
#check LeanFormalizations.CartesianClosedCurrying.across
#check LeanFormalizations.CartesianClosedCurrying.curryingTriangle
#check LeanFormalizations.CartesianClosedCurrying.across_naturality_left
#check LeanFormalizations.CartesianClosedCurrying.across_naturality_right
#check LeanFormalizations.CartesianClosedCurrying.across_naturality_codomain

#print axioms CategoryTheory.MonoidalClosed.internalHomAdjunction₂
#print axioms CategoryTheory.BraidedCategory.ofCartesianMonoidalCategory
#print axioms CategoryTheory.BraidedCategory.curriedBraidingNatIso
#print axioms CategoryTheory.BraidedCategory.tensorLeftIsoTensorRight
#print axioms CategoryTheory.Adjunction.ofNatIsoLeft
#print axioms CategoryTheory.Adjunction.homEquiv_ofNatIsoLeft_apply
#print axioms CategoryTheory.ParametrizedAdjunction.mk'
#print axioms CategoryTheory.ParametrizedAdjunction.homEquiv_naturality_one
#print axioms CategoryTheory.ParametrizedAdjunction.homEquiv_naturality_two
#print axioms CategoryTheory.ParametrizedAdjunction.homEquiv_naturality_three
#print axioms CategoryTheory.ParametrizedAdjunction.homEquiv_symm_naturality_one
#print axioms CategoryTheory.ParametrizedAdjunction.homEquiv_symm_naturality_two
#print axioms CategoryTheory.ParametrizedAdjunction.homEquiv_symm_naturality_three
#print axioms LeanFormalizations.CartesianClosedCurrying.rightTensorAdj
#print axioms LeanFormalizations.CartesianClosedCurrying.leftPath
#print axioms LeanFormalizations.CartesianClosedCurrying.rightPath
#print axioms LeanFormalizations.CartesianClosedCurrying.leftPath_apply
#print axioms LeanFormalizations.CartesianClosedCurrying.flippedParam
#print axioms LeanFormalizations.CartesianClosedCurrying.across
#print axioms LeanFormalizations.CartesianClosedCurrying.curryingTriangle
#print axioms LeanFormalizations.CartesianClosedCurrying.across_naturality_left
#print axioms LeanFormalizations.CartesianClosedCurrying.across_naturality_right
#print axioms LeanFormalizations.CartesianClosedCurrying.across_naturality_codomain
#print axioms RVA12Regression.movingLeftTrue
#print axioms RVA12Regression.movingRightTrue
#print axioms RVA12Regression.movingAcrossTrue
#print axioms RVA12Regression.movingLeftFalse
