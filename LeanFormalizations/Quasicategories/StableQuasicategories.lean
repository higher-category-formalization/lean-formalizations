module

public import LeanFormalizations.Quasicategories.CoherentSquareLimits

/-!
# Stable quasicategories

We use the pullback–pushout formulation of Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Theorem 4.2.2 (1). The fiber and cofiber formulation
appears in Cnossen, Definition 4.2.1, and Lurie, *Higher Algebra*,
Definition 1.1.1.9.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- A pointed quasicategory admitting pullbacks and pushouts in which both
universal properties agree on each coherent square. -/
structure IsStableQuasicategory (X : SSet.{u}) : Prop where
  quasicategory : SSet.Quasicategory X
  pointed : IsPointed X
  hasPullbacks : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsLimitCone p c
  hasPushouts : ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ X, ∃ c, IsColimitCocone p c
  isPullbackSquare_iff_isPushoutSquare : ∀ s : CoherentSquare X,
    IsPullbackSquare s ↔ IsPushoutSquare s

variable {X : SSet.{u}}

/-- In a stable quasicategory, each cospan extends to a square with both universal properties. -/
theorem IsStableQuasicategory.exists_bicartesianCone (h : IsStableQuasicategory X)
    (p : (Λ[2, 2] : SSet.{u}) ⟶ X) :
    ∃ c : (leftJoinExtensions p) _⦋0⦌,
      IsLimitCone p c ∧ IsPushoutSquare ((squareConeEquiv X).symm ⟨p, c⟩) := by
  obtain ⟨c, hc⟩ := h.hasPullbacks p
  exact ⟨c, hc, (h.isPullbackSquare_iff_isPushoutSquare _).mp
    ((isPullbackSquare_iff_isLimitCone p c).mpr hc)⟩

/-- In a stable quasicategory, each span extends to a square with both universal properties. -/
theorem IsStableQuasicategory.exists_bicartesianCocone (h : IsStableQuasicategory X)
    (p : (Λ[2, 0] : SSet.{u}) ⟶ X) :
    ∃ c : (joinExtensions p) _⦋0⦌,
      IsPullbackSquare ((squareCoconeEquiv X).symm ⟨p, c⟩) ∧ IsColimitCocone p c := by
  obtain ⟨c, hc⟩ := h.hasPushouts p
  exact ⟨c, (h.isPullbackSquare_iff_isPushoutSquare _).mpr
    ((isPushoutSquare_iff_isColimitCocone p c).mpr hc), hc⟩

end LeanFormalizations.Quasicategories
