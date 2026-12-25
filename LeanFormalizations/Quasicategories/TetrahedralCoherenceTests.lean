module

import LeanFormalizations.Quasicategories.TetrahedralCoherence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.TetrahedralCoherenceTests

-- The actual prescribed boundary maps, with vertex/edge labels unchanged.
example {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌}
    {e₀₁ : X.Edge x₀ x₁} {e₁₂ : X.Edge x₁ x₂} {e₀₂ : X.Edge x₀ x₂}
    (b : (∂Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : yonedaEquiv (boundary.ι 2 ≫ b) = e₀₁.edge)
    (h₀ : yonedaEquiv (boundary.ι 0 ≫ b) = e₁₂.edge)
    (h₁ : yonedaEquiv (boundary.ι 1 ≫ b) = e₀₂.edge)
    (t : Δ[2] ⟶ X) (ht : ∂Δ[2].ι ≫ t = b) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) :=
  (literalTriangle_extension_iff b h₂ h₀ h₁).2 ⟨t, ht⟩

private abbrev LoopCat := SingleObj ℕ
private abbrev star : LoopCat := SingleObj.star ℕ

private def loop (n : ℕ) :
    (nerve LoopCat).Edge (nerveEquiv.symm star) (nerveEquiv.symm star) :=
  nerve.edgeMk (n : star ⟶ star)

private theorem loop_triangle_iff (a b c : ℕ) :
    Nonempty (Edge.CompStruct (loop a) (loop b) (loop c)) ↔ b * a = c :=
  nerve.nonempty_compStruct_iff (C := LoopCat) (x₀ := star) (x₁ := star) (x₂ := star)
    (a : star ⟶ star) (b : star ⟶ star) (c : star ⟶ star)

-- Both fixed triangles, with nonidentity moving loops, are present.
-- The exact same long diagonal is allowed on both remaining faces.
example : Nonempty (Edge.CompStruct (loop 6) (loop 5) (loop 30)) ↔
    Nonempty (Edge.CompStruct (loop 2) (loop 15) (loop 30)) := by
  obtain ⟨t₃⟩ := (loop_triangle_iff 2 3 6).2 (by decide)
  obtain ⟨t₀⟩ := (loop_triangle_iff 3 5 15).2 (by decide)
  exact tetrahedral_commute_iff t₃ t₀

example : Nonempty (Edge.CompStruct (loop 6) (loop 5) (loop 30)) ∧
    Nonempty (Edge.CompStruct (loop 2) (loop 15) (loop 30)) :=
  ⟨(loop_triangle_iff 6 5 30).2 (by decide), (loop_triangle_iff 2 15 30).2 (by decide)⟩

-- Change only the long diagonal 30 to 31. Both remaining triangles fail,
-- so the coherence statement is an equivalence and not existence.
example : ¬ Nonempty (Edge.CompStruct (loop 6) (loop 5) (loop 31)) ∧
    ¬ Nonempty (Edge.CompStruct (loop 2) (loop 15) (loop 31)) :=
  ⟨fun h ↦ (by decide : 5 * 6 ≠ (31 : ℕ)) ((loop_triangle_iff 6 5 31).1 h),
    fun h ↦ (by decide : 15 * 2 ≠ (31 : ℕ)) ((loop_triangle_iff 2 15 31).1 h)⟩

-- Distinct parallel loops are not related by an identity-leg triangle.
example : ¬ Nonempty (Edge.CompStruct
    (Edge.id (X := nerve LoopCat) (nerveEquiv.symm star)) (loop 2) (loop 3)) := by
  have h : loop 1 = Edge.id (X := nerve LoopCat) (nerveEquiv.symm star) :=
    nerve.edgeMk_id (C := LoopCat) star
  rw [← h]
  intro ht
  exact (by decide : 2 * 1 ≠ (3 : ℕ)) ((loop_triangle_iff 1 2 3).1 ht)

-- A moving nonidentity loop is reflexive in every prescribed variant.
example : Nonempty (Edge.CompStruct
      (Edge.id (X := nerve LoopCat) (nerveEquiv.symm star)) (loop 2) (loop 2)) ∧
    Nonempty (Edge.CompStruct (loop 2)
      (Edge.id (X := nerve LoopCat) (nerveEquiv.symm star)) (loop 2)) :=
  ⟨⟨Edge.CompStruct.idComp (loop 2)⟩, ⟨Edge.CompStruct.compId (loop 2)⟩⟩

#print axioms literalTriangle_extension_iff
#print axioms tetrahedral_commute_iff
#print axioms prescribedSourceIdentityHomotopy_equivalence
#print axioms prescribedIdentityHomotopy_relations
#print axioms prescribedIdentityHomotopy_all_equivalence

end LeanFormalizations.Quasicategories.TetrahedralCoherenceTests
