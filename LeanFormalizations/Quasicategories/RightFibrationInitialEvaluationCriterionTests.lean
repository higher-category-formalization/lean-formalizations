module

import LeanFormalizations.Quasicategories.RightFibrationInitialEvaluationCriterion
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.RightFibrationInitialEvaluationCriterionTests
open SSet KanHomotopyCategory

private abbrev I := (Δ[1] : SSet.{0})
private abbrev T := (SimplicialObject.const (Type 0)).obj Unit
private abbrev K := (SimplicialObject.const (Type 0)).obj (Fin 2)
private abbrev q : K ⟶ T := SSet.const ()
private abbrev c : I ⟶ T := SSet.const ()
private noncomputable abbrev projection : pullback q c ⟶ I := pullback.snd q c

private theorem projection_kan : Fibration projection := by
  let : Fibration q := SSet.fibration_of_const q
  exact kanFibration_pullback_snd q c

private theorem projection_right : rightFibrations projection := by
  have h := (HomotopicalAlgebra.fibration_iff projection).mp projection_kan
  rw [kanFibrations_eq_left_inf_right] at h
  exact h.2

-- The genuine walking edge, in a Kan fibration with two-sheet fibers.
private theorem twoSheetReverseTransport :
    IsIso (reverseEdgeTransport projection projection_right (𝟙 I)) := by
  let := projection_kan
  exact isIso_reverseEdgeTransport_of_kanFibration _ _ _

private theorem twoSheetInitialEvaluation :
    (monomorphisms SSet.{0}).rlp (edgeSectionEvaluation projection (𝟙 I) 1) :=
  (isIso_reverseEdgeTransport_iff_rlp_initial _ _ _).mp twoSheetReverseTransport

#print axioms isIso_rightEdgeEvaluationClass_initial_iff_rlp
#print axioms isIso_reverseEdgeTransport_iff_rlp_initial
#print axioms isIso_reverseEdgeTransport_of_kanFibration
#print axioms twoSheetReverseTransport
#print axioms twoSheetInitialEvaluation

end LeanFormalizations.Quasicategories.RightFibrationInitialEvaluationCriterionTests
