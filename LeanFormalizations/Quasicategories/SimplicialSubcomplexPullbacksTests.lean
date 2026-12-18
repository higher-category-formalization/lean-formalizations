module

import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace SSet.Subcomplex

private abbrev D : (Δ[1] : SSet.{0}).Subcomplex := stdSimplex.face {1}
private abbrev collapse : (Δ[2] : SSet.{0}) ⟶ Δ[1] := stdSimplex.σ (0 : Fin 2)
private abbrev side : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ (0 : Fin 3)

-- The degeneracy identifies vertices 0 and 1. The side starts at vertex 1
-- and ends at vertex 2, so restriction to the preimage of {1} retains its end.
example :
    D.preimage collapse < ⊤ ∧
      IsPullback (D.fromPreimage collapse) (D.preimage collapse).ι D.ι collapse ∧
      (D.preimageIsoPullback collapse).hom ≫ pullback.fst collapse D.ι =
        (D.preimage collapse).ι ∧
      (D.preimageIsoPullback collapse).hom ≫ pullback.snd collapse D.ι =
        D.fromPreimage collapse ∧
      (D.preimage collapse).fromPreimage side ≫ (D.preimageIsoPullback collapse).hom =
        (D.preimageIsoPullback (side ≫ collapse)).hom ≫
          ((Over.pullback D.ι).map
            (Over.homMk side rfl : Over.mk (side ≫ collapse) ⟶ Over.mk collapse)).left := by
  have hProper : D.preimage collapse < ⊤ := by
    refine lt_of_le_of_ne le_top fun hTop ↦ ?_
    let v : (Δ[2] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hv : v ∈ (D.preimage collapse).obj (op ⦋0⦌) := by
      rw [hTop]
      exact Set.mem_univ _
    change collapse.app (op ⦋0⦌) v ∈ D.obj (op ⦋0⦌) at hv
    have hzero := (stdSimplex.mem_face_iff _ _).1 hv (0 : Fin 1)
    change (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) at hzero
    exact Fin.zero_ne_one (Finset.mem_singleton.1 hzero)
  exact ⟨hProper, D.isPullback_fromPreimage collapse, D.preimageIsoPullback_hom_fst collapse,
    D.preimageIsoPullback_hom_snd collapse, D.preimageIsoPullback_hom_naturality collapse side⟩

end SSet.Subcomplex
