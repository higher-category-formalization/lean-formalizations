module

public import LeanFormalizations.Quasicategories.OvercategoryJoinLifting
public import LeanFormalizations.Quasicategories.StandardBoundaryHornJoinPushout
public import LeanFormalizations.Quasicategories.ZeroBoundaryHornJoinPushout
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Overcategory restriction along a left horn

For a diagram on a standard simplex in a quasicategory, restriction along
a left horn has the right lifting property against every monomorphism.
The two join pushouts give the standard boundary cases of the lifting
argument in HTT §2.1.2.
-/

public section

open CategoryTheory MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Restricting a simplicial overcategory along a left horn has the
right lifting property against all simplicial monomorphisms. -/
theorem rlp_monomorphisms_leftJoinExtensionsRestrict_horn
    {X : SSet.{u}} [SSet.Quasicategory X] {n : ℕ} (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1)) (p : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRestrict (SSet.horn (n + 1) i).ι p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  cases m with
  | zero =>
    let e := prefixPointJoinStdIso.{u} (n + 1)
    let q := (SSet.horn (n + 2) i.succ).ι ≫ e.inv
    refine hasLiftingProperty_leftJoinExtensionsRestrict_of_isPushout _ _ p
      (zeroBoundaryHornJoin_isPushout i).flip (q := q) ?_ ?_ (zeroBoundaryHornJoin_innerAnodyne i hi)
    · dsimp only [q, e]
      rw [← Category.assoc, zeroBoundaryJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · dsimp only [q, e]
      rw [← Category.assoc, prefixPointJoinHornToHorn_ι, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
  | succ m =>
    let e := standardBoundaryHornJoinIso.{u} m n
    let q := (SSet.horn (m + n + 3) (standardBoundaryHornJoinIndex (m := m) i)).ι ≫ e.inv
    refine hasLiftingProperty_leftJoinExtensionsRestrict_of_isPushout _ _ p
      (standardBoundaryHornJoin_isPushout (m := m) i) (q := q) ?_ ?_
      (standardBoundaryHornJoin_innerAnodyne (m := m) i hi)
    · dsimp only [q, e]
      rw [← Category.assoc, standardBoundaryJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · dsimp only [q, e]
      rw [← Category.assoc, standardHornJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]

end LeanFormalizations.Quasicategories
