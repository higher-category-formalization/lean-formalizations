module

import LeanFormalizations.CategoryTheory.TerminalSliceLifting
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory Limits LeanFormalizations.CategoryTheory

private def cell : PEmpty.{1} ⟶ PUnit.{1} := TypeCat.ofHom PEmpty.elim
private def overFalse : PUnit ⟶ Bool := TypeCat.ofHom fun _ ↦ false
private def overTrue : PUnit ⟶ Bool := TypeCat.ofHom fun _ ↦ true

-- The identity over the two-element base lifts against every specialization of the cell.
example (b : PUnit ⟶ Bool) :
    HasLiftingProperty (Over.homMk cell rfl : Over.mk (cell ≫ b) ⟶ Over.mk b)
      (terminal.from (Over.mk (𝟙 Bool))) := by
  apply (hasLiftingProperty_terminalOver_iff _ cell).2
  change HasLiftingProperty cell (𝟙 Bool)
  infer_instance

-- The same cell over true has no lift into the point over false.
example :
    ¬ HasLiftingProperty (Over.homMk cell rfl :
      Over.mk (cell ≫ overTrue) ⟶ Over.mk overTrue) (terminal.from (Over.mk overFalse)) := by
  intro h
  have sq : CommSq cell cell (Over.mk overFalse).hom overTrue := ⟨by ext x; exact x.elim⟩
  obtain ⟨l⟩ := (hasLift_of_hasLiftingProperty_terminalOver sq h).exists_lift
  have hl := congrArg (fun f : PUnit ⟶ Bool ↦ f PUnit.unit) l.fac_right
  change false = true at hl
  cases hl
