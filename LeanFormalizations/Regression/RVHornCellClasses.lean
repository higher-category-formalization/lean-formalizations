module

import LeanFormalizations.Quasicategories.HornCellClasses

open CategoryTheory MorphismProperty Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace RVHornCellClassesTests

open LeanFormalizations.RVHornCellClasses
open LeanFormalizations.Quasicategories

/-- The identity square on a literal horn inclusion has no diagonal:
evaluate the prospective right equation on the actual top simplex. -/
private theorem hornNoSelfLift (n : ℕ) (i : Fin (n + 1)) :
    ¬ HasLiftingProperty (SSet.horn.{u} n i).ι (SSet.horn.{u} n i).ι := by
  intro h
  let j := (SSet.horn.{u} n i).ι
  let sq : CommSq (𝟙 _) j j (𝟙 _) := ⟨by simp⟩
  let _ : sq.HasLift := h.sq_hasLift sq
  let s : (Δ[n] : SSet.{u}) _⦋n⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  have hs := ConcreteCategory.congr_hom (congr_app sq.fac_right (op ⦋n⦌)) s
  let x := sq.lift.app (op ⦋n⦌) s
  have hx : x.val = s := hs
  have hmem := x.property
  rw [hx] at hmem
  obtain ⟨k, _, hk⟩ := (SSet.mem_horn_iff_notMem_range s i).1 hmem
  exact hk ⟨k, by rfl⟩

/-- Move the horn from the first endpoint to the last endpoint of the walking arrow. -/
theorem movingLeft :
    leftCells.{u} (SSet.horn 1 0).ι ∧
    allCells.{u} (SSet.horn 1 0).ι ∧
    ¬ leftFibrations.{u} (SSet.horn 1 0).ι := by
  refine ⟨leftHorn 0 0 (by decide), allHorn 0 0, ?_⟩
  rw [← leftCells_rlp]
  intro h
  exact hornNoSelfLift 1 0 (h _ (leftHorn 0 0 (by decide)))

theorem movingRight :
    rightCells.{u} (SSet.horn 1 1).ι ∧
    allCells.{u} (SSet.horn 1 1).ι ∧
    ¬ rightFibrations.{u} (SSet.horn 1 1).ι := by
  refine ⟨rightHorn 0 1 (by decide), allHorn 0 1, ?_⟩
  rw [← rightCells_rlp]
  intro h
  exact hornNoSelfLift 1 1 (h _ (rightHorn 0 1 (by decide)))

/-- The inner horn starts in dimension two, and its own lifting square fails. -/
theorem movingInner :
    innerCells.{u} (SSet.horn 2 1).ι ∧
    ¬ SSet.innerFibrations.{u} (SSet.horn 2 1).ι ∧
    ¬ fibrations SSet.{u} (SSet.horn 2 1).ι := by
  refine ⟨innerHorn 0 1 (by decide) (by decide), ?_, ?_⟩
  · rw [← innerCells_rlp]
    intro h
    exact hornNoSelfLift 2 1 (h _ (innerHorn 0 1 (by decide) (by decide)))
  · rw [← allCells_rlp]
    intro h
    exact hornNoSelfLift 2 1 (h _ (allHorn 1 1))

end RVHornCellClassesTests

#print axioms RVHornCellClassesTests.movingLeft
#print axioms RVHornCellClassesTests.movingRight
#print axioms RVHornCellClassesTests.movingInner
