module

public import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The walking arrow has no endpoint-preserving map into its core

This is the concrete walking-arrow obstruction in Riehl–Verity,
*Elements of ∞-Category Theory*, Non-Example 1.3.7, p. 29:
<https://elements-book.github.io/elements.pdf#page=43>.
At the terminal Kan complex, the standard simplicial homs identify with the
target and its core. The ordinary core action on a point fixes its image under
the inclusion, by `equivalenceCoreMap_ι`, which gives the endpoint conditions.
The theorem below proves only the simplicial-set obstruction.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace SSet

private theorem coreNerve_edge_endpoints
    {P : Type u} [PartialOrder P]
    {x y : (equivalenceCore (nerve P) : SSet.{u}) _⦋0⦌}
    (e : (equivalenceCore (nerve P) : SSet.{u}).Edge x y) :
    nerveEquiv x.1 = nerveEquiv y.1 := by
  obtain ⟨I⟩ := edge_invStruct_equivalenceCore e
  let j := (equivalenceCore (nerve P)).ι
  exact le_antisymm (leOfHom (nerve.homEquiv (e.map j)))
    (leOfHom (nerve.homEquiv (I.inv.map j)))

/-- No simplicial map from the walking-arrow nerve into its core fixes both vertices
under the literal core inclusion. -/
theorem not_exists_walkingArrowCoreMap_fixingEndpoints :
    ¬ ∃ r : nerve (Fin 2) ⟶ (equivalenceCore (nerve (Fin 2)) : SSet.{0}),
      (r ≫ (equivalenceCore (nerve (Fin 2))).ι).app
          (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2)) =
        nerveEquiv.symm (0 : Fin 2) ∧
      (r ≫ (equivalenceCore (nerve (Fin 2))).ι).app
          (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2)) =
        nerveEquiv.symm (1 : Fin 2) := by
  rintro ⟨r, h₀, h₁⟩
  change (r.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2))).1 =
    nerveEquiv.symm (0 : Fin 2) at h₀
  change (r.app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2))).1 =
    nerveEquiv.symm (1 : Fin 2) at h₁
  let e := nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  have h := coreNerve_edge_endpoints (e.map r)
  change
    nerveEquiv (r.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2))).1 =
    nerveEquiv (r.app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2))).1 at h
  exact (show (0 : Fin 2) ≠ 1 by decide)
    (by simpa only [h₀, h₁, Equiv.apply_symm_apply] using h)

end SSet
