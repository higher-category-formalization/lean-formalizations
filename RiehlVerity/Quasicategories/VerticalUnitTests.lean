module

import RiehlVerity.Quasicategories.VerticalUnit
import all LeanFormalizations.Quasicategories.RightFibrationRelativeLiftTests
import LeanFormalizations.Quasicategories.FilteredDiagrams

/-!
Use the projection from the walking edge with two codiscrete labels.
The vertical deformation ends on the true sheet and moves the false one.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.VerticalUnitTests
open RightFibrationRelativeLiftTests SSet.HomotopyCategory

private theorem moves : p ≫ sec ≠ 𝟙 E := by
  intro h
  apply wrongBoundary
  apply Over.OverMorphism.ext
  change v ≫ sec = lift v (label false)
  exact (show v ≫ sec = lift v (label false) ≫ (p ≫ sec) by
    rw [← Category.assoc, show lift v (label false) ≫ p = v from lift_fst _ _]).trans
      (by rw [h, Category.comp_id])

private theorem iso :
    ∃ e : ((ihom I).obj E).Edge
        (SSet.yonedaEquiv (curry (fst I Δ[0] ≫ sec)))
        (SSet.yonedaEquiv (curry (fst I Δ[0] ≫ sec))),
      SSet.yonedaEquiv.symm e.edge = curry (sec ▷ Δ[1] ≫ H) ∧ IsIso (homMk e) := by
  let : I.Quasicategory :=
    (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory
  have hl := trivialKanFibration_fst_nerveCodiscrete I Bool
  rw [← SSet.rlp_monomorphisms] at hl
  let : InnerFibration p := (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hp)
  let : E.Quasicategory := quasicategory_of_innerFibration p
  have hw : H ≫ p = fst E I ≫ p := lift_fst _ _
  obtain ⟨e, he, hi, _⟩ := VerticalUnit.whisker p sec (lift_fst _ _) H h₀ h₁ hw (by
    intro a d b hd _
    have sq : CommSq d (boundary 2).ι p b := ⟨hd⟩
    obtain ⟨l⟩ := ((hl _ inferInstance).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left, l.fac_right⟩)
  exact ⟨e, he, hi⟩

end LeanFormalizations.Quasicategories.VerticalUnitTests
