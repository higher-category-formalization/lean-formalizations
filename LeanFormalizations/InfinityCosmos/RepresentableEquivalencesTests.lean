module

import LeanFormalizations.InfinityCosmos.RepresentableEquivalences
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

open CategoryTheory Bicategory
open LeanFormalizations.InfinityCosmos.RepresentableEquivalence

universe u' v' w'

section
variable {B : Type u'} [Bicategory.{w',v'} B] {a b : B} (f : a ⟶ b)

example (h : ∀ X : B, (postcomp X f).IsEquivalence) :
    ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) :=
  (hasInverse_iff_postcomp_isEquivalence f).2 h

example (h : ∀ X : B, (postcomp X f).IsEquivalence) :
    ∃ e : Bicategory.Equivalence a b, e.hom = f :=
  (exists_adjointEquivalence_iff_postcomp f).2 h

example (h₀ : (postcomp b f).EssSurj) (h₁ : (postcomp a f).Full)
    (h₂ : (postcomp a f).Faithful) :
    ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) :=
  hasInverse_of_postcomp_tests f h₀ h₁ h₂

end

private def swapBool : Bool ≃ Bool where
  toFun := fun x => !x
  invFun := fun x => !x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

private abbrev swapOrdinary := Discrete.equivalence swapBool
private abbrev Q := Cat.of (Discrete Bool)
private abbrev swap : Q ⟶ Q := swapOrdinary.functor.toCatHom

-- The actual equivalence moves the original false object to true.
example : (swap.toFunctor.obj (Discrete.mk false) : Discrete Bool).as = true := rfl

example (X : Cat.{0,0}) : (postcomp X swap).IsEquivalence :=
  postcomp_isEquivalence_of_inverse X
    (Cat.Hom.isoMk swapOrdinary.unitIso) (Cat.Hom.isoMk swapOrdinary.counitIso)

-- In contrast, selecting the initial object of [1] fails the actual
-- target representable test (the identity is not in the essential image).
private abbrev A := Cat.of (Fin 1)
private abbrev C := Cat.of (Fin 2)
private abbrev select0 : A ⟶ C :=
  ((Functor.const (Fin 1)).obj (0 : Fin 2)).toCatHom

example : ¬ (postcomp C select0).EssSurj := by
  intro h
  let g : C ⟶ A := (postcomp C select0).objPreimage (𝟙 C)
  let ε : g ≫ select0 ≅ 𝟙 C := (postcomp C select0).objObjPreimageIso (𝟙 C)
  have e : (1 : Fin 2) ⟶ (0 : Fin 2) := ε.inv.toNatTrans.app (1 : Fin 2)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom e)

#print axioms postcomp_isEquivalence_of_inverse
#print axioms hasInverse_of_postcomp_tests
#print axioms hasInverse_iff_postcomp_isEquivalence
#print axioms exists_adjointEquivalence_iff_postcomp
