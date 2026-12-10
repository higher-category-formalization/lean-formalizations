module

public import LeanFormalizations.Quasicategories.FilteredVertexCones
public import LeanFormalizations.Quasicategories.PosetNerveCones
public import LeanFormalizations.Quasicategories.PosetNerveSubsets
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.LatticeIntervals
import Mathlib.Data.Set.Finite.Lattice

/-!
# Upper bounds in filtered nerves of posets

For the forward implication of HTT Example 5.3.1.8, apply filteredness to the
discrete diagram of a small subset. The cone vertex is an upper bound because
the cone has an edge from each diagram vertex to its new vertex.
For the reverse implication, factor the diagram through a principal downset
and use its greatest element to extend the diagram across its right cone.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace LeanFormalizations.Quasicategories

/-- Every `κ`-small subset of a poset whose nerve is `κ`-filtered has a common
upper bound, as in the forward implication of HTT Example 5.3.1.8. -/
theorem exists_upperBound_of_isKappaFiltered_nerve {P : Type u} [PartialOrder P]
    {κ : Cardinal.{v}} (hP : IsKappaFiltered (nerve P) κ) (S : Set P) (hS : HasCardinalLT S κ) :
    ∃ b : P, ∀ a ∈ S, a ≤ b := by
  obtain ⟨apex, edges⟩ := hP.exists_commonTarget hS (fun a ↦ ComposableArrows.mk₀ a.val)
  refine ⟨apex.obj 0, fun a ha ↦ ?_⟩
  obtain ⟨e⟩ := edges ⟨a, ha⟩
  exact leOfHom (CategoryTheory.nerve.homEquiv e)

/-- If every `κ`-small subset of a poset is bounded above, its nerve is
`κ`-filtered. -/
theorem isKappaFiltered_nerve_of_upperBounds {P : Type u} [PartialOrder P]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hUpper : ∀ S : Set P, HasCardinalLT S κ → ∃ b : P, ∀ a ∈ S, a ≤ b) :
    IsKappaFiltered (nerve P) κ where
  quasicategory := inferInstance
  isRegular := hκ
  extend {K} hK f := by
    let vertex (x : K _⦋0⦌) : P := (f.app (op ⦋0⦌) x).obj 0
    have hSmall : HasCardinalLT (Set.range vertex) κ := by
      refine hK.vertices.of_surjective (fun x ↦ ⟨vertex x, Set.mem_range_self x⟩) ?_
      rintro ⟨y, x, rfl⟩
      exact ⟨x, rfl⟩
    obtain ⟨b, hb⟩ := hUpper (Set.range vertex) hSmall
    obtain ⟨g, hg⟩ := exists_lift_nerveSubset (Set.Iic b) f
      (fun x ↦ hb (vertex x) (Set.mem_range_self x))
    obtain ⟨G, hG⟩ := (isKappaFiltered_nerve_of_orderTop (↥(Set.Iic b)) hκ).extend hK g
    exact ⟨G ≫ nerveSubsetInclusion _, by rw [← Category.assoc, hG, hg]⟩

/-- HTT Example 5.3.1.8: the nerve of a poset is `κ`-filtered exactly when
every `κ`-small subset has an upper bound. -/
theorem isKappaFiltered_nerve_iff {P : Type u} [PartialOrder P] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve P) κ ↔
      ∀ S : Set P, HasCardinalLT S κ → ∃ b : P, ∀ a ∈ S, a ≤ b :=
  ⟨exists_upperBound_of_isKappaFiltered_nerve, isKappaFiltered_nerve_of_upperBounds hκ⟩

example : ∃ b : ULift.{u} (Fin 2), ∀ a : ULift.{u} (Fin 2), a ≤ b := by
  have h := (isKappaFiltered_iff_of_iso (SSet.stdSimplex.isoNerve.{u} 1) Cardinal.aleph0.{u}).1
    (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  obtain ⟨b, hb⟩ := exists_upperBound_of_isKappaFiltered_nerve h Set.univ
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact ⟨b, fun a ↦ hb a (Set.mem_univ a)⟩

example : IsFiltered (nerve ℕ) ∧ ¬(∃ b : ℕ, ∀ a : ℕ, a ≤ b) := by
  constructor
  · apply (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
    intro S hS
    let finiteSubset : Finite (↥S) := (hasCardinalLT_aleph0_iff (↥S)).1 hS
    exact S.toFinite.bddAbove
  · rintro ⟨b, hb⟩
    exact Nat.not_succ_le_self b (hb (b + 1))

end LeanFormalizations.Quasicategories
