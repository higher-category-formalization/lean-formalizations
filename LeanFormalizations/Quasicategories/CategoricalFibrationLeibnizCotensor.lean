module

public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Leibniz cotensors of categorical fibrations

The pushout-product criterion and its lifting adjunction give the
fibration clause of Cisinski, Corollary 3.6.4.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

namespace SSet

/-- The Leibniz cotensor of a categorical fibration along a simplicial
monomorphism is a categorical fibration. -/
theorem categoricalFibrations.pullbackObjObjπ {A B X Y : SSet.{u}}
    {i : A ⟶ B} [Mono i] {p : X ⟶ Y} (hp : categoricalFibrations p)
    (sq : internalHom.PullbackObjObj i p) :
    categoricalFibrations sq.π := by
  intro K L j hj
  let : Mono j := hj.1
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod sq]
  exact hp prod.ι (categoricalAnodyneExtensions_pushoutObjObjι prod (.inr hj.2))

end SSet
