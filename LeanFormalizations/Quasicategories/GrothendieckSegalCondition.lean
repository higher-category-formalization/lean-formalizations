module

public import LeanFormalizations.Quasicategories.SimplexCoordinatesRestriction

/-!
# The literal Grothendieck–Segal condition

Cisinski, Higher Categories and Homotopical Algebra, 1.4.10.
For every n ≥ 2 the map is precomposition by the actual geometric
spine inclusion, not an unlinked equivalence with a type of paths.
The existing coordinate spine is the union of closed consecutive
edge faces in positive degrees.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SimplexCoordinate

/-- Restriction of a supplied standard-simplex map along the actual spine. -/
def grothendieckSegalRestriction (X : SSet.{u}) (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⟶ X) →
      ((spineSubcomplex.{u} n : SSet.{u}) ⟶ X) :=
  fun f ↦ (spineSubcomplex.{u} n).ι ≫ f

/-- Cisinski's Grothendieck–Segal condition for an arbitrary simplicial set. -/
def HasGrothendieckSegalCondition (X : SSet.{u}) : Prop :=
  ∀ n : ℕ, 2 ≤ n → Function.Bijective (grothendieckSegalRestriction X n)

/-- The literal union of consecutive closed edge faces gives exactly the
same condition, with the actual inclusion in every degree n ≥ 2. -/
theorem hasGrothendieckSegalCondition_iff_faceUnion (X : SSet.{u}) :
    HasGrothendieckSegalCondition X ↔
      ∀ n : ℕ, 2 ≤ n → Function.Bijective
        (fun f : (Δ[n] : SSet.{u}) ⟶ X ↦
          (⨆ i : Fin n, stdSimplex.face.{u} {i.castSucc, i.succ}).ι ≫ f) := by
  constructor
  · intro h n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [← spine_succ_eq n]
      exact h (n + 1) hn
  · intro h n hn
    cases n with
    | zero => omega
    | succ n =>
      unfold grothendieckSegalRestriction
      rw [spine_succ_eq n]
      exact h (n + 1) hn

end LeanFormalizations.Quasicategories
