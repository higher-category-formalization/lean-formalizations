module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMatching
public import LeanFormalizations.CompleteSegalSpaces.Segal

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The inner-horn Segal condition for the coherent nerve

The actual horizontal restriction of a coherent nerve is the vertical
singularization of a simplicial exponential restriction. For a
quasicategory and a horizontal inner horn, the exponential restriction
lifts against every monomorphism. Vertical singularization preserves
this lifting property, giving the horn condition of Riehl–Verity E.2.1(ii).

The resulting statement isolates the Reedy fibrancy requirement in the
definition of a Segal space.
-/

public section

open CategoryTheory MonoidalClosed MorphismProperty
open SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The horizontal restriction of the coherent nerve of a quasicategory along
an inner horn has the right lifting property against all monomorphisms. -/
theorem coherentNerve_horizontalHornRestriction_rlp_monomorphisms
    (A : SSet.{u}) [Quasicategory A] {n : ℕ} (i : Fin (n + 3))
    (hi : 0 < i) (hn : i < Fin.last (n + 2)) :
    (monomorphisms SSet).rlp (horizontalRestriction (coherentNerve.obj A) (horn (n + 2) i).ι) := by
  let e : Arrow.mk (horizontalRestriction (coherentNerve.obj A) (horn (n + 2) i).ι) ≅
      Arrow.mk (ordinalGroupoidSingular.map ((pre (horn (n + 2) i).ι).app A)) :=
    Arrow.isoMk (coherentNerveWeightedLimitIso Δ[n + 2] A) (coherentNerveWeightedLimitIso (horn (n + 2) i) A)
      (coherentNerveWeightedLimitIso_natural_weight (horn (n + 2) i).ι A).symm
  exact ((monomorphisms SSet).rlp.arrow_mk_iso_iff e).2
    (ordinalGroupoidSingular_rlp_monomorphisms
      ((innerAnodyneExtensions.horn_ι (n := n + 2) (i := i) hi hn).rlp_pre (Q := A)))

/-- For the coherent nerve of a quasicategory, the inner-horn Segal condition
holds in every degree, so Reedy fibrancy is the remaining Segal-space condition. -/
theorem coherentNerve_isSegalSpace_iff_isReedyFibrant (A : SSet.{u}) [Quasicategory A] :
    IsSegalSpace (coherentNerve.obj A) ↔ IsReedyFibrant (coherentNerve.obj A) := by
  refine ⟨And.left, fun h ↦ ⟨h, fun n i hi hn ↦ ?_⟩⟩
  rw [← SSet.rlp_monomorphisms]
  exact coherentNerve_horizontalHornRestriction_rlp_monomorphisms A i hi hn

-- The horizontal inner two-horn of the walking arrow gives a genuine restriction map.
example :
    (monomorphisms SSet.{0}).rlp
      (horizontalRestriction (coherentNerve.obj (nerve (Fin 2))) (horn 2 1).ι) :=
  coherentNerve_horizontalHornRestriction_rlp_monomorphisms (nerve (Fin 2))
    (n := 0) 1 (by decide) (by decide)

end LeanFormalizations.CompleteSegalSpaces
