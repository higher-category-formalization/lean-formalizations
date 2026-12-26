module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

import Mathlib.Tactic.FinCases

/-!
# Commutative boundary triangles and composition witnesses

Cisinski, Higher Categories and Homotopical Algebra, Definition 1.4.7
(printed pp. 16–17). A given boundary triangle commutes exactly when
it extends to the standard two-simplex. A composition of two specified
edges is a long edge in such a commutative triangle.

The existing Mathlib `Edge.CompStruct` is the witness type. The comparison
uses the actual supplied boundary map, not just an abstract compatible
triple, and does not require a quasicategory. No new notion of composition
is introduced.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌}
  {e₀₁ : X.Edge x₀ x₁} {e₁₂ : X.Edge x₁ x₂} {e₀₂ : X.Edge x₀ x₂}

/-- A commutative triangle in the literal sense of 1.4.7:
the given map on the entire boundary admits an extension. -/
abbrev IsCommutativeBoundaryTriangle (t : (∂Δ[2] : SSet.{u}) ⟶ X) : Prop :=
  ∃ c : (Δ[2] : SSet.{u}) ⟶ X, (boundary 2).ι ≫ c = t

private theorem coface_eq_of_boundary_filler
    {t : (∂Δ[2] : SSet.{u}) ⟶ X}
    {c : (Δ[2] : SSet.{u}) ⟶ X}
    (hc : (boundary 2).ι ≫ c = t) (i : Fin 3) :
    stdSimplex.δ i ≫ c = boundary.ι i ≫ t := by
  rw [← hc, ← Category.assoc, boundary.ι_ι]

/-- The literal extensions of the supplied triangle correspond to the
existing composition witnesses for its original three edges. -/
noncomputable def boundaryTriangleFillersEquivCompStruct
    (t : (∂Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : boundary.ι (2 : Fin 3) ≫ t = yonedaEquiv.symm e₀₁.edge)
    (h₀ : boundary.ι (0 : Fin 3) ≫ t = yonedaEquiv.symm e₁₂.edge)
    (h₁ : boundary.ι (1 : Fin 3) ≫ t = yonedaEquiv.symm e₀₂.edge) :
    {c : (Δ[2] : SSet.{u}) ⟶ X // (boundary 2).ι ≫ c = t} ≃
      Edge.CompStruct e₀₁ e₁₂ e₀₂ where
  toFun c := Edge.CompStruct.mk (yonedaEquiv c.1)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, coface_eq_of_boundary_filler c.2, h₂,
        Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, coface_eq_of_boundary_filler c.2, h₀,
        Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, coface_eq_of_boundary_filler c.2, h₁,
        Equiv.apply_symm_apply])
  invFun d := ⟨yonedaEquiv.symm d.simplex, by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, boundary.ι_ι]
    fin_cases i
    · exact d.δ_zero_yonedaEquiv_symm.trans h₀.symm
    · exact d.δ_one_yonedaEquiv_symm.trans h₁.symm
    · exact d.δ_two_yonedaEquiv_symm.trans h₂.symm⟩
  left_inv c := by
    apply Subtype.ext
    exact yonedaEquiv.symm_apply_apply c.1
  right_inv d := by
    apply Edge.CompStruct.ext
    exact yonedaEquiv.apply_symm_apply d.simplex

/-- Forward computation is the actual Yoneda image of the chosen filler. -/
@[simp] theorem boundaryTriangleFillersEquivCompStruct_simplex
    (t : (∂Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : boundary.ι (2 : Fin 3) ≫ t = yonedaEquiv.symm e₀₁.edge)
    (h₀ : boundary.ι (0 : Fin 3) ≫ t = yonedaEquiv.symm e₁₂.edge)
    (h₁ : boundary.ι (1 : Fin 3) ≫ t = yonedaEquiv.symm e₀₂.edge)
    (c : {c : (Δ[2] : SSet.{u}) ⟶ X // (boundary 2).ι ≫ c = t}) :
    ((boundaryTriangleFillersEquivCompStruct (e₀₁ := e₀₁) (e₁₂ := e₁₂) (e₀₂ := e₀₂) t h₂ h₀ h₁) c).simplex =
      yonedaEquiv c.1 := (rfl)

/-- Reverse computation is the actual map represented by the specified
composition witness, with no choice of another filler. -/
@[simp] theorem boundaryTriangleFillersEquivCompStruct_symm_val
    (t : (∂Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : boundary.ι (2 : Fin 3) ≫ t = yonedaEquiv.symm e₀₁.edge)
    (h₀ : boundary.ι (0 : Fin 3) ≫ t = yonedaEquiv.symm e₁₂.edge)
    (h₁ : boundary.ι (1 : Fin 3) ≫ t = yonedaEquiv.symm e₀₂.edge)
    (d : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    ((boundaryTriangleFillersEquivCompStruct (e₀₁ := e₀₁) (e₁₂ := e₁₂) (e₀₂ := e₀₂) t h₂ h₀ h₁).symm d).1 =
      yonedaEquiv.symm d.simplex := (rfl)

/-- The first clause of Definition 1.4.7, with the given triangle and
the precise three original restriction maps. -/
theorem isCommutativeBoundaryTriangle_iff_nonempty_compStruct
    (t : (∂Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : boundary.ι (2 : Fin 3) ≫ t = yonedaEquiv.symm e₀₁.edge)
    (h₀ : boundary.ι (0 : Fin 3) ≫ t = yonedaEquiv.symm e₁₂.edge)
    (h₁ : boundary.ι (1 : Fin 3) ≫ t = yonedaEquiv.symm e₀₂.edge) :
    IsCommutativeBoundaryTriangle t ↔ Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨boundaryTriangleFillersEquivCompStruct (e₀₁ := e₀₁) (e₁₂ := e₁₂) (e₀₂ := e₀₂) t h₂ h₀ h₁ ⟨c, hc⟩⟩
  · rintro ⟨d⟩
    let c := (boundaryTriangleFillersEquivCompStruct (e₀₁ := e₀₁) (e₁₂ := e₁₂) (e₀₂ := e₀₂) t h₂ h₀ h₁).symm d
    exact ⟨c.1, c.2⟩

/-- The second clause of Definition 1.4.7: the specified long edge is a
composition of the other two precisely when their literal triple gives
a commutative boundary triangle. This uses no general choice of filler
and requires no existence of any other composition. -/
theorem nonempty_compStruct_iff_exists_commutativeBoundaryTriangle :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) ↔
      ∃ t : (∂Δ[2] : SSet.{u}) ⟶ X,
        (boundary.ι (2 : Fin 3) ≫ t = yonedaEquiv.symm e₀₁.edge) ∧
        (boundary.ι (0 : Fin 3) ≫ t = yonedaEquiv.symm e₁₂.edge) ∧
        (boundary.ι (1 : Fin 3) ≫ t = yonedaEquiv.symm e₀₂.edge) ∧
        IsCommutativeBoundaryTriangle t := by
  constructor
  · rintro ⟨d⟩
    let c := yonedaEquiv.symm d.simplex
    refine ⟨(boundary 2).ι ≫ c, ?_, ?_, ?_, ⟨c, rfl⟩⟩
    · simpa only [← Category.assoc, boundary.ι_ι, c] using d.δ_two_yonedaEquiv_symm
    · simpa only [← Category.assoc, boundary.ι_ι, c] using d.δ_zero_yonedaEquiv_symm
    · simpa only [← Category.assoc, boundary.ι_ι, c] using d.δ_one_yonedaEquiv_symm
  · rintro ⟨t, h₂, h₀, h₁, h⟩
    exact (isCommutativeBoundaryTriangle_iff_nonempty_compStruct (e₀₁ := e₀₁) (e₁₂ := e₁₂) (e₀₂ := e₀₂) t h₂ h₀ h₁).1 h

end LeanFormalizations.Quasicategories
