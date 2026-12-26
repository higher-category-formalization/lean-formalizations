module

import LeanFormalizations.Quasicategories.OneSidedFibrationSimplexPullbackCriterion
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace Cisinski527Tests

private abbrev K : SSet.{0} := Λ[2, 1]
private abbrev D : SSet.{0} := Δ[2]
private abbrev J : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev T : SSet.{0} := (SimplicialObject.const (Type 0)).obj Unit
private abbrev p : J ⟶ T := SSet.const ()
private abbrev b : K ⟶ T := SSet.const ()
private abbrev P : pullback p b ⟶ K := pullback.snd p b
private abbrev probe : (Δ[1] : SSet.{0}) ⟶ K := horn.ι 1 2 (by decide)

-- A genuinely nonmonic discrete family, pulled back to the raw inner horn.
-- All local one-sided test facts use existing Kan and base-change stock, not
-- the candidate implication being tested.
private theorem p_oneSided : leftFibrations p ∧ rightFibrations p := by
  have hp := (HomotopicalAlgebra.fibration_iff _).1 (SSet.fibration_of_const p)
  rw [kanFibrations_eq_left_inf_right] at hp
  exact hp

private theorem all_right_tests (n : ℕ) (σ : (Δ[n] : SSet.{0}) ⟶ K) :
    rightFibrations (pullback.snd P σ) :=
  rightFibrations.of_isPullback (IsPullback.of_hasPullback P σ)
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback p b) p_oneSided.2)

private theorem all_left_tests (n : ℕ) (σ : (Δ[n] : SSet.{0}) ⟶ K) :
    leftFibrations (pullback.snd P σ) :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback P σ)
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback p b) p_oneSided.1)

example : rightFibrations P ∧ leftFibrations P ∧
    rightFibrations (pullback.snd P probe) ∧ leftFibrations (pullback.snd P probe) := by
  have hr := (rightFibrations_iff_forall_simplexPullback P).2 all_right_tests
  have hl := (leftFibrations_iff_forall_simplexPullback P).2 all_left_tests
  exact ⟨hr, hl, (rightFibrations_iff_forall_simplexPullback P).1 hr 1 probe,
    (leftFibrations_iff_forall_simplexPullback P).1 hl 1 probe⟩

-- The two lifts cover the same original K and yield distinct free labels.
example : ¬ Mono P := by
  intro hp
  let : Mono P := hp
  let s₀ : K ⟶ pullback p b := pullback.lift (SSet.const false) (𝟙 K) (by
    simp [p, b])
  let s₁ : K ⟶ pullback p b := pullback.lift (SSet.const true) (𝟙 K) (by
    simp [p, b])
  have he : s₀ = s₁ := (cancel_mono P).1 (by simp [P, s₀, s₁])
  have h := congrArg (fun f : K ⟶ pullback p b ↦ f ≫ pullback.fst p b) he
  simp only [s₀, s₁, pullback.lift_fst] at h
  have hv := congrArg (fun f : K ⟶ J ↦ f.app (op ⦋0⦌)
    (horn.distinguishedVertex (1 : Fin 3))) h
  change false = true at hv
  exact Bool.false_ne_true hv

private abbrev bad : K ⟶ D := (horn 2 1).ι

private theorem no_split_inner_horn (l : D ⟶ K) (h : l ≫ bad = 𝟙 D) : False := by
  let z : D _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
  have he := ConcreteCategory.congr_hom (congr_app h (op ⦋2⦌)) z
  change (l.app (op ⦋2⦌) z).val = z at he
  have hz : z ∈ (horn 2 1).obj (op ⦋2⦌) := by
    rw [← he]
    exact (l.app (op ⦋2⦌) z).property
  exact objEquiv_symm_notMem_horn_of_isIso (1 : Fin 3) (𝟙 ⦋2⦌) hz

-- A failed inner horn lift in the actual degree-two pullback over the
-- identity of Δ². This is a forbidden lift for BOTH one-sided fibrations.
private theorem no_lift_in_actual_test :
    ¬ HasLiftingProperty bad (pullback.snd bad (𝟙 D)) := by
  intro h
  let : HasLiftingProperty bad (pullback.snd bad (𝟙 D)) := h
  let a : K ⟶ pullback bad (𝟙 D) := pullback.lift (𝟙 K) bad (by simp)
  let sq : CommSq a bad (pullback.snd bad (𝟙 D)) (𝟙 D) := ⟨by simp [a]⟩
  apply no_split_inner_horn (sq.lift ≫ pullback.fst bad (𝟙 D))
  rw [Category.assoc, pullback.condition, Category.comp_id, sq.fac_right]

example :
    ¬ rightFibrations (pullback.snd bad (𝟙 D)) ∧
    ¬ leftFibrations (pullback.snd bad (𝟙 D)) :=
  ⟨fun h => no_lift_in_actual_test
      (h _ (rightHornInclusions.intro (n := 1) (1 : Fin 3) (by decide))),
    fun h => no_lift_in_actual_test
      (h _ (leftHornInclusions.intro (n := 1) (1 : Fin 3) (by decide)))⟩

example : ¬ rightFibrations bad ∧ ¬ leftFibrations bad :=
  ⟨fun h => no_lift_in_actual_test
      ((rightFibrations_iff_forall_simplexPullback bad).1 h 2 (𝟙 D) _
        (rightHornInclusions.intro (n := 1) (1 : Fin 3) (by decide))),
    fun h => no_lift_in_actual_test
      ((leftFibrations_iff_forall_simplexPullback bad).1 h 2 (𝟙 D) _
        (leftHornInclusions.intro (n := 1) (1 : Fin 3) (by decide)))⟩

end Cisinski527Tests

#print axioms LeanFormalizations.Quasicategories.rightFibrations_iff_forall_simplexPullback
#print axioms LeanFormalizations.Quasicategories.leftFibrations_iff_forall_simplexPullback
