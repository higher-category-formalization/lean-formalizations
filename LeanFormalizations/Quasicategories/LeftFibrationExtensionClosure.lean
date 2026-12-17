module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Closure of strict left-fibration extensions

The composition and retract steps in Hebestreit–Heuts–Ruit, *A short proof of the
straightening theorem*, Proposition 5.8. The extension square is cartesian with
the original total simplicial set and its projection.
-/

public section

open CategoryTheory CategoryTheory.Limits MorphismProperty

universe u

namespace LeanFormalizations.Quasicategories

/-- Base maps along which every left fibration has an extension with the given
fibration as its pullback. -/
@[expose] def admitsLeftFibrationExtensions : MorphismProperty SSet.{u} :=
  fun A B f ↦ ∀ ⦃E : SSet.{u}⦄ (p : E ⟶ A), leftFibrations p →
    ∃ (F : SSet.{u}) (q : F ⟶ B) (e : E ⟶ F), leftFibrations q ∧ IsPullback e p q f

instance : admitsLeftFibrationExtensions.{u}.IsMultiplicative where
  id_mem _ := fun {_} p hp ↦ ⟨_, p, 𝟙 _, hp, IsPullback.of_id_fst⟩
  comp_mem f g hf hg := by
    intro E p hp
    obtain ⟨F, q, e, hq, h₁⟩ := hf p hp
    obtain ⟨G, r, d, hr, h₂⟩ := hg q hq
    exact ⟨G, r, e ≫ d, hr, h₁.paste_horiz h₂⟩

/-- Pulling back along a retraction gives an extension along its section. -/
theorem admitsLeftFibrationExtensions_of_retraction {A B : SSet.{u}} {i : A ⟶ B}
    (r : B ⟶ A) (hr : i ≫ r = 𝟙 A) : admitsLeftFibrationExtensions i := by
  intro E p hp
  have h := IsPullback.of_hasPullback p r
  have hid : IsPullback (𝟙 E) p p (i ≫ r) := by
    rw [hr]
    exact IsPullback.of_id_fst
  exact ⟨_, _, _, leftFibrations.of_isPullback h hp, hid.of_right' h⟩

instance : admitsLeftFibrationExtensions.{u}.IsStableUnderRetracts where
  of_retract {A B A' B' f g} h hg := by
    intro E p hp
    obtain ⟨E', p', s, hp', hsource⟩ :=
      admitsLeftFibrationExtensions_of_retraction h.r.left h.retract_left p hp
    obtain ⟨F', q', t, hq', hext⟩ := hg p' hp'
    have houter : IsPullback (s ≫ t) p q' (f ≫ h.i.right) := by
      rw [← h.i_w]
      exact hsource.paste_horiz hext
    have htarget := IsPullback.of_hasPullback q' h.i.right
    exact ⟨pullback q' h.i.right, pullback.snd _ _, _,
      leftFibrations.of_isPullback htarget hq', houter.of_right' htarget⟩

end LeanFormalizations.Quasicategories
