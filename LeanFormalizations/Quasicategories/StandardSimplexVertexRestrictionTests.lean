module

import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

-- The two degeneracies of the standard triangle remain distinct after
-- restricting along the actual pullback of the boundary of the interval.
example :
    let p : (Δ[2] : SSet.{0}) ⟶ Δ[1] := stdSimplex.σ (0 : Fin 2)
    let q : (Δ[2] : SSet.{0}) ⟶ Δ[1] := stdSimplex.σ (1 : Fin 2)
    pullback.fst p (boundary 1).ι ≫ p ≠ pullback.fst p (boundary 1).ι ≫ q := by
  dsimp only
  intro h
  have he := stdSimplex_hom_ext_of_boundary_pullback (by decide) (stdSimplex.σ (0 : Fin 2)) h
  have hv := congrArg (fun a : (Δ[2] : SSet.{0}) ⟶ Δ[1] ↦
    (SSet.yonedaEquiv a : (Δ[1] : SSet.{0}) _⦋2⦌) 1) he
  exact absurd hv (by decide)

end LeanFormalizations.Quasicategories
