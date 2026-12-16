module

import LeanFormalizations.Quasicategories.KappaFilteredProducts
import LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-! Tests with separate universes for the simplicial sets, their lifts, and the cardinal. -/

open CategoryTheory Limits
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

example :
    IsKappaRightExact
      (SSet.uliftFunctor.{1, 0}.map (prod.fst : (Δ[1] : SSet.{0}) ⨯ Δ[1] ⟶ Δ[1]))
      Cardinal.aleph0.{2} := by
  have h : IsKappaFiltered (Δ[1] : SSet.{0}) Cardinal.aleph0.{2} :=
    isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0
  let : (Δ[1] : SSet.{0}).Quasicategory := h.quasicategory
  exact (isKappaRightExact_ulift_iff _ _).2 (isKappaRightExact_prodFst h)

-- The right-fibration test may use any total space in the larger universe.
example {C D : SSet.{0}} (f : C ⟶ D) {κ : Cardinal.{2}} (hf : IsKappaRightExact f κ)
    {E : SSet.{1}} (p : E ⟶ (SSet.uliftFunctor.{1, 0}).obj D)
    (hp : rightFibrations p) (hE : IsKappaFiltered E κ) :
    IsKappaFiltered (pullback ((SSet.uliftFunctor.{1, 0}).map f) p) κ :=
  ((isKappaRightExact_ulift_iff f κ).2 hf).baseChange p hp hE

end LeanFormalizations.Quasicategories
