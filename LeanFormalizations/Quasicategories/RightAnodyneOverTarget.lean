module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Right-anodyne lifting over the target

The pullback reduction in HTT Proposition 4.1.2.1 (3) ⇒ (1) tests strict extensions
against right fibrations over the target of the anodyne map. This file proves
the lifting equivalence without the contravariant model structure.
-/

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace LeanFormalizations.Quasicategories

/-- Right-anodyne maps can be tested by strict extensions over their own target. -/
theorem rightAnodyneExtensions_iff_strictExtensionOverTarget
    {A B : SSet.{u}} (i : A ⟶ B) :
    rightAnodyneExtensions i ↔
      ∀ ⦃T : SSet.{u}⦄ (p : T ⟶ B), rightFibrations p →
        ∀ (a : A ⟶ T), a ≫ p = i →
          ∃ b : B ⟶ T, i ≫ b = a ∧ b ≫ p = 𝟙 B := by
  constructor
  · intro hi T p hp a ha
    let sq : CommSq a i p (𝟙 B) := ⟨by simpa only [Category.comp_id] using ha⟩
    obtain ⟨l⟩ := ((hi p hp).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  · intro hi X Y p hp
    refine ⟨fun {a f} sq ↦ ?_⟩
    have hp' : rightFibrations (pullback.snd p f) :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback p f) hp
    obtain ⟨b, hb, hb'⟩ := hi (pullback.snd p f) hp'
      (pullback.lift a i sq.w) (pullback.lift_snd _ _ _)
    exact CommSq.HasLift.mk'
      { l := b ≫ pullback.fst p f
        fac_left := by rw [← Category.assoc, hb, pullback.lift_fst]
        fac_right := by
          rw [Category.assoc, pullback.condition, ← Category.assoc, hb', Category.id_comp] }

end LeanFormalizations.Quasicategories
