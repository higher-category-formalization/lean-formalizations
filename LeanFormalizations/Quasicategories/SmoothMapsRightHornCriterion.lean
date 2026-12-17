module

public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import LeanFormalizations.Quasicategories.SmoothMaps

import LeanFormalizations.Quasicategories.SimplicialSlicePullbackLifting

/-!
# The right-horn criterion for smooth maps

Smoothness can be tested on right horns over the base. The dependent product
transfers the horn tests to the right lifting property in the slice. This is
the reduction used in
[HTT §4.1.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L478-L493).
-/

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- A simplicial map is smooth exactly when every right horn over the base
pulls back to a right anodyne map. -/
theorem smoothMaps_iff_rightHornPullbacks {X Y : SSet.{u}} (p : X ⟶ Y) :
    smoothMaps p ↔ ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i →
      ∀ (b : (Δ[n + 1] : SSet.{u}) ⟶ Y),
        rightAnodyneExtensions ((Over.pullback p).map
          (Over.homMk (SSet.horn (n + 1) i).ι :
            Over.mk ((SSet.horn (n + 1) i).ι ≫ b) ⟶ Over.mk b)).left := by
  refine (slicePullback_llp_iff_generators p rightHornInclusions rightFibrations).trans ⟨?_, ?_⟩
  · intro h n i hi b
    exact h _ (rightHornInclusions.intro i hi) b
  · intro h U V j hj b
    obtain @⟨n, k, hk⟩ := hj
    exact h n k hk b

end LeanFormalizations.Quasicategories
