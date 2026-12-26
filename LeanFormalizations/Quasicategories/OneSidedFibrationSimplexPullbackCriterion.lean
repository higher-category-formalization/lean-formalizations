module

public import LeanFormalizations.Quasicategories.LeftRightFibrations

/-!
# One-sided fibration detection on actual simplex pullbacks

Cisinski, Higher Categories and Homotopical Algebra, Proposition 5.2.7,
printed p. 199 (PDF p. 215). All simplicial sets and maps are arbitrary.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem hasLiftingProperty_of_simplexPullbacks
    {X Y K : SSet.{u}} {p : X ⟶ Y} {n : ℕ} {i : K ⟶ Δ[n]}
    (h : ∀ σ : (Δ[n] : SSet.{u}) ⟶ Y,
      HasLiftingProperty i (pullback.snd p σ)) : HasLiftingProperty i p := by
  constructor
  intro a σ sq
  let : HasLiftingProperty i (pullback.snd p σ) := h σ
  let t := pullback.lift a i sq.w
  let s : CommSq t i (pullback.snd p σ) (𝟙 _) := ⟨by simp [t]⟩
  refine CommSq.HasLift.mk' ⟨s.lift ≫ pullback.fst p σ, ?_, ?_⟩
  · rw [← Category.assoc, s.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, s.fac_right, Category.id_comp]

/-- A right fibration is detected on the actual pullback along every standard
simplex of the base, with the original pullback projection. -/
theorem rightFibrations_iff_forall_simplexPullback {X Y : SSet.{u}} (p : X ⟶ Y) :
    rightFibrations p ↔ ∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ Y),
      rightFibrations (pullback.snd p σ) := by
  constructor
  · intro hp n σ
    exact rightFibrations.of_isPullback (IsPullback.of_hasPullback p σ) hp
  · intro h
    rintro _ _ _ @⟨n, i, hi⟩
    exact hasLiftingProperty_of_simplexPullbacks
      (fun σ ↦ h (n + 1) σ _ (rightHornInclusions.intro i hi))

/-- A left fibration is detected on the same actual pullbacks, using the left
horn indices, with no global inner fibration hypothesis. -/
theorem leftFibrations_iff_forall_simplexPullback {X Y : SSet.{u}} (p : X ⟶ Y) :
    leftFibrations p ↔ ∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ Y),
      leftFibrations (pullback.snd p σ) := by
  constructor
  · intro hp n σ
    exact leftFibrations.of_isPullback (IsPullback.of_hasPullback p σ) hp
  · intro h
    rintro _ _ _ @⟨n, i, hi⟩
    exact hasLiftingProperty_of_simplexPullbacks
      (fun σ ↦ h (n + 1) σ _ (leftHornInclusions.intro i hi))

end LeanFormalizations.Quasicategories
