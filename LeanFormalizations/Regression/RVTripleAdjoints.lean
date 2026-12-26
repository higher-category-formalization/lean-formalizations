module

import LeanFormalizations.CategoryTheory.TripleAdjoints
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Order.Fin.Basic

/-! Actual concrete adjoint triples in Cat. The positive functor swaps the
two distinct discrete objects, with its specified inverse as BOTH adjoints.
The negative functor collapses the walking arrow to a point; its adjoints
are the different endpoint selections. The finite natural transformation
construction and triangle readback use the already checked B.4.3 pattern.
-/
open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace LeanFormalizations.RVTripleAdjoints

namespace Moving

private theorem discreteHomUnique {x y : Discrete Bool} (m k : x ⟶ y) :
    m = k := Subsingleton.elim _ _

private def swapBool : Bool ≃ Bool where
  toFun x := !x
  invFun x := !x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

private abbrev E := Discrete.equivalence swapBool

private def posLeft :
    Bicategory.Adjunction E.inverse.toCatHom E.functor.toCatHom where
  unit := (Cat.Hom.isoMk E.counitIso.symm).hom
  counit := (Cat.Hom.isoMk E.unitIso.symm).hom
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @discreteHomUnique _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @discreteHomUnique _ _ _ _))

private def posRight :
    Bicategory.Adjunction E.functor.toCatHom E.inverse.toCatHom where
  unit := (Cat.Hom.isoMk E.unitIso).hom
  counit := (Cat.Hom.isoMk E.counitIso).hom
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @discreteHomUnique _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @discreteHomUnique _ _ _ _))

private instance posCounitIso : IsIso posLeft.counit := by
  change IsIso (Cat.Hom.isoMk E.unitIso.symm).hom
  infer_instance

private instance posUnitIso : IsIso posRight.unit :=
  (counit_isIso_iff_unit posLeft posRight).mp inferInstance

private theorem actualSwapMoves :
    (E.functor.obj (Discrete.mk false) : Discrete Bool).as = true := rfl

private theorem actualPositiveUnit : IsIso posRight.unit :=
  inferInstance

private theorem actualPositiveInverse :
    conjugateEquiv (posRight.comp posLeft) (Bicategory.Adjunction.id _) (inv posLeft.counit) =
      inv posRight.unit :=
  inverse_counit_conjugate_inverse_unit posLeft posRight

private theorem finiteHomUnique {n : ℕ} {x y : Fin n} (m k : x ⟶ y) :
    m = k := Subsingleton.elim _ _

private abbrev collapse : Fin 2 ⥤ Fin 1 := (Functor.const (Fin 2)).obj 0
private abbrev bottomChoice : Fin 1 ⥤ Fin 2 := (Functor.const (Fin 1)).obj 0
private abbrev topChoice : Fin 1 ⥤ Fin 2 := (Functor.const (Fin 1)).obj (Fin.last 1)

private def negLeftUnit : 𝟭 (Fin 1) ≅ bottomChoice ⋙ collapse :=
  NatIso.ofComponents (fun x => eqToIso (Fin.eq_zero x))
    (by intro _ _ _; exact Subsingleton.elim _ _)

private def negLeftCounit : collapse ⋙ bottomChoice ⟶ 𝟭 (Fin 2) where
  app x := homOfLE (Fin.zero_le x)
  naturality := by intro _ _ _; exact Subsingleton.elim _ _

private def negLeft : Bicategory.Adjunction bottomChoice.toCatHom collapse.toCatHom where
  unit := (Cat.Hom.isoMk negLeftUnit).hom
  counit := Cat.Hom₂.ofNatTrans negLeftCounit
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 2 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 1 _ _ _ _))

private def negRightUnit : 𝟭 (Fin 2) ⟶ collapse ⋙ topChoice where
  app x := homOfLE (Fin.le_last x)
  naturality := by intro _ _ _; exact Subsingleton.elim _ _

private def negRightCounit : topChoice ⋙ collapse ≅ 𝟭 (Fin 1) :=
  NatIso.ofComponents (fun x => eqToIso (Fin.eq_zero x).symm)
    (by intro _ _ _; exact Subsingleton.elim _ _)

private def negRight : Bicategory.Adjunction collapse.toCatHom topChoice.toCatHom where
  unit := Cat.Hom₂.ofNatTrans negRightUnit
  counit := (Cat.Hom.isoMk negRightCounit).hom
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 1 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 2 _ _ _ _))

private theorem actualNegativeCounit : ¬ IsIso negLeft.counit := by
  intro h
  let _ : IsIso negLeft.counit := h
  have e : (Fin.last 1 : Fin 2) ≤ (0 : Fin 2) :=
    @leOfHom (Fin 2) _ (Fin.last 1) 0
      ((inv negLeft.counit).toNatTrans.app (Fin.last 1))
  exact (by decide : ¬ Fin.last 1 ≤ (0 : Fin 2)) e

private theorem actualNegativeUnit : ¬ IsIso negRight.unit :=
  fun h => actualNegativeCounit ((counit_isIso_iff_unit negLeft negRight).mpr h)

end Moving
end LeanFormalizations.RVTripleAdjoints

#print axioms LeanFormalizations.RVTripleAdjoints.Moving.actualSwapMoves
#print axioms LeanFormalizations.RVTripleAdjoints.Moving.actualPositiveUnit
#print axioms LeanFormalizations.RVTripleAdjoints.Moving.actualPositiveInverse
#print axioms LeanFormalizations.RVTripleAdjoints.Moving.actualNegativeCounit
#print axioms LeanFormalizations.RVTripleAdjoints.Moving.actualNegativeUnit

end
