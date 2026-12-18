module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Vertex restriction for maps to a standard simplex

Maps to a simplex agree if they agree after precomposition with a map
surjective on vertices. For a positive-dimensional simplex, restriction along
its boundary has this property after any pullback. This gives the
compatibility with the base in the positive-dimensional extension step of
[HTT Proposition 3.1.3.5, printed p. 157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175).
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Maps into a standard simplex are determined by their values on vertices. -/
theorem stdSimplex_hom_ext_on_vertices {A : SSet.{u}} {n : ℕ}
    {f g : A ⟶ (Δ[n] : SSet.{u})}
    (h : ∀ a : A _⦋0⦌, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) a) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply SSet.stdSimplex.ext
  intro i
  let k := (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op
  have hf := congrArg (fun m : A.obj (op ⦋d⦌) ⟶ (Δ[n] : SSet.{u}).obj (op ⦋0⦌) ↦ m a)
    (f.naturality k)
  have hg := congrArg (fun m : A.obj (op ⦋d⦌) ⟶ (Δ[n] : SSet.{u}).obj (op ⦋0⦌) ↦ m a)
    (g.naturality k)
  have hv := h (A.map k a)
  change f.app (op ⦋0⦌) (A.map k a) = (Δ[n] : SSet.{u}).map k (f.app _ a) at hf
  change g.app (op ⦋0⦌) (A.map k a) = (Δ[n] : SSet.{u}).map k (g.app _ a) at hg
  rw [hf, hg] at hv
  exact congrArg (fun (v : (Δ[n] : SSet.{u}) _⦋0⦌) ↦ v (0 : Fin 1)) hv

/-- The first projection of a simplicial pullback is surjective on vertices
when the opposite leg is surjective on vertices. -/
theorem surjective_vertices_of_isPullback {A B P Z : SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (pb : IsPullback a b f g) (hg : Function.Surjective (g.app (op ⦋0⦌))) :
    Function.Surjective (a.app (op ⦋0⦌)) := by
  intro x
  obtain ⟨y, hy⟩ := hg (f.app (op ⦋0⦌) x)
  let xv : (Δ[0] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm x
  let yv : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm y
  have w : xv ≫ f = yv ≫ g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    simpa only [xv, yv, Equiv.apply_symm_apply] using hy.symm
  refine ⟨SSet.yonedaEquiv (pb.lift xv yv w), ?_⟩
  rw [← SSet.yonedaEquiv_comp, pb.lift_fst]
  exact Equiv.apply_symm_apply _ _

/-- A vertex-surjective map tests equality of maps to a standard simplex. -/
theorem stdSimplex_hom_ext_of_surjective_vertices {A B : SSet.{u}} {n : ℕ}
    (i : A ⟶ B) (hi : Function.Surjective (i.app (op ⦋0⦌)))
    {f g : B ⟶ (Δ[n] : SSet.{u})} (h : i ≫ f = i ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  intro y
  obtain ⟨x, rfl⟩ := hi y
  exact congrArg (fun a : A ⟶ (Δ[n] : SSet.{u}) ↦ a.app (op ⦋0⦌) x) h

/-- The boundary of a positive-dimensional standard simplex contains every vertex. -/
theorem surjective_vertices_boundary_ι {n : ℕ} (hn : 0 < n) :
    Function.Surjective ((boundary.{u} n).ι.app (op ⦋0⦌)) := by
  intro x
  refine ⟨⟨x, ?_⟩, rfl⟩
  rw [boundary_obj_eq_univ 0 n hn]
  trivial

/-- Two maps to a positive-dimensional simplex agree if they agree on the actual
pullback of its boundary along a chosen structure map. -/
theorem stdSimplex_hom_ext_of_boundary_pullback {A : SSet.{u}} {n : ℕ} (hn : 0 < n)
    (p : A ⟶ (Δ[n] : SSet.{u})) {f g : A ⟶ (Δ[n] : SSet.{u})}
    (h : pullback.fst p (boundary n).ι ≫ f = pullback.fst p (boundary n).ι ≫ g) :
    f = g :=
  stdSimplex_hom_ext_of_surjective_vertices _
    (surjective_vertices_of_isPullback (IsPullback.of_hasPullback p (boundary n).ι)
      (surjective_vertices_boundary_ι hn)) h

end LeanFormalizations.Quasicategories
