module

public import LeanFormalizations.Quasicategories.InnerHornOrdinaryNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Fundamental categories of inner anodyne extensions

Cisinski, *Higher Categories and Homotopical Algebra*, Lemma 3.3.12.
-/

public section

open CategoryTheory

universe u

namespace LeanFormalizations.Quasicategories

/-- The fundamental category functor sends an inner anodyne extension to
an isomorphism of categories. -/
theorem hoFunctor_isIso_of_innerAnodyne {X Y : SSet.{u}} {i : X ⟶ Y}
    (hi : SSet.innerAnodyneExtensions i) :
    IsIso (SSet.hoFunctor.map i) := by
  let f := SSet.hoFunctor.map i
  have hf : SSet.innerFibrations (nerveFunctor.map f) :=
    (SSet.innerFibration_iff _).1 (ordinaryNerveMap_innerFibration f.toFunctor)
  have : HasLiftingProperty f f :=
    (nerveAdjunction.hasLiftingProperty_iff i f).2 (hi _ hf)
  let sq : CommSq (𝟙 _) f f (𝟙 _) := ⟨by simp⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

end LeanFormalizations.Quasicategories
