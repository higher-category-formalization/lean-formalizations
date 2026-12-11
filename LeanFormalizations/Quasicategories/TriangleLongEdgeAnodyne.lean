module

public import LeanFormalizations.Quasicategories.OvercategoryRelativeAnodyne

import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The long edge of a standard triangle is left anodyne

Attach the other edge of the first outer two-horn at its initial vertex.
Composing with the horn inclusion gives the long-edge coface. Relative
overcategory restriction along this coface over an inner fibration
therefore has all-monomorphism lifting.

[HTT Proposition 2.4.1.7 proof](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L123-L132)
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

/-- The long edge of the standard two-simplex is left anodyne. -/
theorem leftAnodyneExtensions_longEdgeTwoSimplex :
    leftAnodyneExtensions (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
  have h₁ : leftAnodyneExtensions horn₂₀.ι₀₂ := by
    change leftFibrations.llp horn₂₀.ι₀₂
    exact leftFibrations.llp.of_isPushout horn₂₀.isPushout.flip leftAnodyneExtensions_initialEndpoint
  have h₂ : leftAnodyneExtensions Λ[2, (0 : Fin 3)].ι := by
    intro _ _ _ hp
    exact hp _ (leftHornInclusions.intro 0 (by decide))
  rw [← horn.ι_ι (0 : Fin 3) 1 (by decide)]
  change leftFibrations.llp _
  exact leftFibrations.llp.comp_mem _ _ h₁ h₂

/-- Over an inner fibration, the actual relative overcategory comparison
from a triangle to its long edge lifts against every simplicial monomorphism. -/
theorem rlp_monomorphisms_leftJoinExtensionsRelativeComparison_longEdge
    {X Y : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) (p : X ⟶ Y) [SSet.InnerFibration p] :
    (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsRelativeComparison (stdSimplex.δ (1 : Fin 3)) σ p) :=
  rlp_monomorphisms_leftJoinExtensionsRelativeComparison_of_leftAnodyne _
    leftAnodyneExtensions_longEdgeTwoSimplex σ p

end LeanFormalizations.Quasicategories
