module

public import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

/-!
# Kan fibers of one-sided fibrations

The pullback of a left or right fibration over any map from a Kan complex
has Kan total space. Taking the test complex to be a point gives the
Kan fibers over vertices used in HTT §2.1.3.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- Pulling back a left fibration along a map from a Kan complex gives a Kan complex. -/
theorem kanComplex_pullback_of_leftFibrations {X Y K : SSet.{u}} [K.KanComplex]
    (p : X ⟶ Y) (hp : leftFibrations p) (f : K ⟶ Y) : (pullback p f).KanComplex := by
  let : Fibration (pullback.snd p f) := fibration_of_leftFibrations_of_kanComplex _
    (leftFibrations.pullback_snd p f hp)
  exact isFibrant_of_fibration (pullback.snd p f)

/-- Pulling back a right fibration along a map from a Kan complex gives a Kan complex. -/
theorem kanComplex_pullback_of_rightFibrations {X Y K : SSet.{u}} [K.KanComplex]
    (p : X ⟶ Y) (hp : rightFibrations p) (f : K ⟶ Y) : (pullback p f).KanComplex := by
  let : Fibration (pullback.snd p f) := fibration_of_rightFibrations_of_kanComplex _
    (rightFibrations.pullback_snd p f hp)
  exact isFibrant_of_fibration (pullback.snd p f)

end LeanFormalizations.Quasicategories
