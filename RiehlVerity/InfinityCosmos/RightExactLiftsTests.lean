module

import RiehlVerity.InfinityCosmos.RightExactLifts
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
A commuting square of left adjoints need not preserve the absolute lifting.
In the walking arrow use the initial-object inclusion and the identity.
An inverse to the comparison would have to give an arrow from 1 to 0.
-/

open CategoryTheory Bicategory

namespace LeanFormalizations.RightExactLiftsTests

open InfinityCosmos.RightExactLifts InfinityCosmos.AbsoluteLiftingAdjunction

noncomputable section

private abbrev P := Cat.of PUnit.{1}
private abbrev I := Cat.of (Fin 2)
private def p : I ⟶ P := ((Functor.const _).obj PUnit.unit).toCatHom
private def i : P ⟶ I := ((Functor.const _).obj (0 : Fin 2)).toCatHom
private def start (x : Fin 2) : (0 : Fin 2) ⟶ x := homOfLE (Fin.zero_le x)
private theorem thin (x : Fin 2) (f g : (0 : Fin 2) ⟶ x) : f = g := Subsingleton.elim _ _

private def a : Bicategory.Adjunction i p where
  unit := 𝟙 _
  counit := ⟨{ app := start
               naturality := by intro x y h; exact thin y _ _ }⟩
  left_triangle := by apply Cat.Hom₂.ext; ext x; rfl
  right_triangle := by apply Cat.Hom₂.ext; ext x; rfl

private def b := Bicategory.Adjunction.id I
private theorem e : i ≫ 𝟙 I = i ≫ 𝟙 I := rfl

private theorem selfSquare : 𝟙 P ≫ i = i ≫ 𝟙 I := rfl

theorem preserved :
    Nonempty (RightLift.IsAbsKan
      (image (eqToHom selfSquare) (eqToHom (rfl : 𝟙 I ≫ 𝟙 I = 𝟙 I ≫ 𝟙 I))
        (RightLift.mk p a.counit))) := by
  apply (exact_iff_preserves _ _ (isAbsoluteRightKanLift a) (isAbsoluteRightKanLift a)).mp
  apply (commuting_square a a selfSquare).mp
  have h : Bicategory.mateEquiv a a (eqToHom selfSquare) = 𝟙 p := by
    apply Cat.Hom₂.ext
    ext x
    rfl
  rw [h]
  exact inferInstanceAs (IsIso (𝟙 p))

theorem fails :
    ¬ IsRightExact (eqToHom e) (eqToHom (rfl : 𝟙 I ≫ 𝟙 I = 𝟙 I ≫ 𝟙 I))
      (isAbsoluteRightKanLift a) (isAbsoluteRightKanLift b) := by
  intro h
  have h' : IsIso (Bicategory.mateEquiv a b (eqToHom e)) :=
    (commuting_square a b e).mpr h
  have back : (1 : Fin 2) ⟶ (0 : Fin 2) :=
    (inv (Bicategory.mateEquiv a b (eqToHom e))).toNatTrans.app (1 : Fin 2)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom back)

theorem notPreserved :
    ¬ Nonempty (RightLift.IsAbsKan
      (image (eqToHom e) (eqToHom (rfl : 𝟙 I ≫ 𝟙 I = 𝟙 I ≫ 𝟙 I))
        (RightLift.mk p a.counit))) :=
  fun H ↦ fails ((exact_iff_preserves _ _ (isAbsoluteRightKanLift a)
    (isAbsoluteRightKanLift b)).mpr H)

end

end LeanFormalizations.RightExactLiftsTests
