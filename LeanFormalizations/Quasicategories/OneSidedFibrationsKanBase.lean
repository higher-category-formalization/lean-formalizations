module

public import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
public import LeanFormalizations.Quasicategories.FibrationDuality

import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.FirstOuterHornFilling
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses

/-!
# One-sided fibrations over a Kan complex

Over a Kan complex the edges detected by the lifting test have inverse
triangles. Reflection by a right fibration and relative outer horn filling
give the missing first horn. Simplicial reversal gives the left case of
HTT Lemma 2.1.3.3.

[Pinned source](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L448-L457).
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem nonempty_invStruct_of_kanComplex {Y : SSet.{u}} [Y.KanComplex] (e : Y _⦋1⦌) :
    Nonempty (Edge.mk' e).InvStruct :=
  edge_mem_equivalenceCore_iff.mp
    (range_le_equivalenceCore_of_kanComplex (𝟙 Y) (op ⦋1⦌) ⟨e, rfl⟩)

/-- A right fibration over a Kan complex is a Kan fibration. -/
theorem fibration_of_rightFibrations_of_kanComplex {X Y : SSet.{u}} [Y.KanComplex]
    (q : X ⟶ Y) (hq : rightFibrations q) : Fibration q := by
  let : InnerFibration q := (innerFibration_iff q).2 (rightFibrations_le_innerFibrations q hq)
  let : X.Quasicategory := quasicategory_of_innerFibration q
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  by_cases hi : i = 0
  · subst i
    cases n with
    | zero =>
      exact ⟨fun {a b} sq ↦ rightFibrations_hasLift_hornOneZero_of_edgeInvStruct hq sq
        (nonempty_invStruct_of_kanComplex (yonedaEquiv b))⟩
    | succ n =>
      have hLift : HasLiftingProperty (horn (0 + n + 2) 0).ι q := by
        refine ⟨fun {a b} sq ↦ ?_⟩
        let edge := Edge.mk' (yonedaEquiv (firstOuterHornInitialEdge n ≫ a))
        have hEdge : Nonempty (edge.map q).InvStruct :=
          ⟨(nonempty_invStruct_of_kanComplex (edge.map q).edge).some.ofEq rfl⟩
        exact hasLift_firstOuterHorn_of_invStruct q n sq
          (rightFibrations_reflect_edgeInvStruct hq edge hEdge)
      have hn : 0 + n + 2 = n + 1 + 1 := by omega
      exact Eq.mp (congrArg (fun m ↦ HasLiftingProperty (horn m 0).ι q) hn) hLift
  · exact hq _ (rightHornInclusions.intro i (Fin.pos_iff_ne_zero.mpr hi))

/-- A left fibration over a Kan complex is a Kan fibration (HTT Lemma 2.1.3.3). -/
theorem fibration_of_leftFibrations_of_kanComplex {X Y : SSet.{u}} [Y.KanComplex]
    (q : X ⟶ Y) (hq : leftFibrations q) : Fibration q := by
  have hOp := fibration_of_rightFibrations_of_kanComplex (opFunctor.map q)
    ((leftFibrations_iff_op_rightFibrations q).1 hq)
  have hKanOp := (HomotopicalAlgebra.fibration_iff _).1 hOp
  rw [kanFibrations_eq_left_inf_right] at hKanOp
  apply (HomotopicalAlgebra.fibration_iff _).2
  rw [kanFibrations_eq_left_inf_right]
  exact ⟨hq, (rightFibrations_iff_op_leftFibrations q).2 hKanOp.1⟩

end LeanFormalizations.Quasicategories
