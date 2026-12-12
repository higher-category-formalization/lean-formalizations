module

public import LeanFormalizations.Quasicategories.RightMappingSpaceFinal
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Strong finality detected by right mapping spaces

[HTT, Proposition 1.2.12.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63).
The right mapping spaces into a vertex are the vertex fibers of its
overcategory projection. In a quasicategory this projection is a right
fibration, so trivial Kan vertex fibers suffice for the lifting criterion.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- A vertex of a quasicategory is strongly final exactly when every
right mapping space into it has a trivial Kan terminal map. -/
theorem isFinal_iff_rlp_monomorphisms_rightMappingSpace {X : SSet.{u}} [X.Quasicategory]
    (y : X _⦋0⦌) : IsFinal X y ↔ ∀ x : X _⦋0⦌,
      (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace x y)) := by
  constructor
  · intro hy x
    rw [SSet.rlp_monomorphisms]
    exact rightMappingSpace_terminal_rlp_of_isFinal x y hy
  · intro h
    apply (isFinal_iff_rlp_leftJoinExtensionsProjection y).2
    apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers _
      (rightFibrations_leftJoinExtensionsProjection _)
    intro v
    obtain ⟨x, rfl⟩ : ∃ x : X _⦋0⦌, SSet.const x = v :=
      ⟨SSet.yonedaEquiv v, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    exact h x

local instance : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
  let e := SSet.stdSimplex.isoNerve.{u} 1
  constructor
  intro n i f hi hn
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling hi hn (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

-- For the walking arrow, the criterion holds at the target.
example (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingSpace x (SSet.stdSimplex.obj₀Equiv.symm 1))) :=
  (isFinal_iff_rlp_monomorphisms_rightMappingSpace _).1 isFinal_stdSimplexOne_one x

-- In the opposite direction even the vertex set is empty.
example : ¬ Nonempty ((rightMappingSpace (SSet.stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))
    (SSet.stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) :=
  fun h ↦ absurd ((nonempty_rightMappingSpace_stdSimplex_vertices_iff _ _).mp h) (by decide)

example : ¬ ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, (monomorphisms SSet.{u}).rlp
    (terminal.from (rightMappingSpace x (SSet.stdSimplex.obj₀Equiv.symm 0))) :=
  fun h ↦ not_isFinal_stdSimplexOne_zero
    ((isFinal_iff_rlp_monomorphisms_rightMappingSpace _).2 h)

end LeanFormalizations.Quasicategories
