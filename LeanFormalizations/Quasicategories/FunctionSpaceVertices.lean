module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Vertices of simplicial function spaces

The Cartesian internal hom represents the functor simplicial set in Jacob Lurie's
[Higher Topos Theory, §1.2.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap1sec2-language.tex#L748-L804).
At the terminal standard simplex its vertices correspond to simplicial maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open CartesianMonoidalCategory (isTerminalTensorUnit)
open scoped Simplicial

universe u

namespace SSet

/-- Simplicial maps correspond to the vertices of the Cartesian internal hom. -/
noncomputable def functionSpaceVertexEquiv (A B : SSet.{u}) :
    (A ⟶ B) ≃ ((ihom A).obj B) _⦋0⦌ :=
  let e := isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  (curryHomEquiv' (X := A) (Y := B)).trans ((e.homCongr (Iso.refl _)).trans yonedaEquiv)

/-- The vertex of a composite is obtained by precomposition in the function space. -/
theorem functionSpaceVertexEquiv_pre {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ((pre f).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv B C g) =
      functionSpaceVertexEquiv A C (f ≫ g) := by
  have h : curry' g ≫ (pre f).app C = curry' (f ≫ g) := by
    rw [curry', curry', curry_pre_app, rightUnitor_naturality_assoc]
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, ← yonedaEquiv_comp, Category.assoc, h]

/-- The vertex of a composite is obtained by postcomposition in the function space. -/
theorem functionSpaceVertexEquiv_post {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ((ihom A).map g).app (op ⦋0⦌) (functionSpaceVertexEquiv A B f) =
      functionSpaceVertexEquiv A C (f ≫ g) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, ← yonedaEquiv_comp, Category.assoc, curry'_ihom_map]

-- The two endpoint maps give distinct vertices of the function space.
example : functionSpaceVertexEquiv Δ[0] (Δ[1] : SSet.{u}) (stdSimplex.δ (0 : Fin 2)) ≠
    functionSpaceVertexEquiv Δ[0] (Δ[1] : SSet.{u}) (stdSimplex.δ (1 : Fin 2)) := by
  intro h
  have he := (functionSpaceVertexEquiv Δ[0] (Δ[1] : SSet.{u})).injective h
  have hn := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
    stdSimplex.obj₀Equiv (yonedaEquiv f)) he
  have : (1 : Fin 2) = 0 := by
    simpa only [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, yonedaEquiv_const,
      Equiv.apply_symm_apply] using hn
  exact (by decide : (1 : Fin 2) ≠ 0) this

example (i : Fin 2) :
    ((pre (stdSimplex.{u}.δ i)).app Δ[1]).app (op ⦋0⦌)
        (functionSpaceVertexEquiv Δ[1] Δ[1] (𝟙 _)) =
      functionSpaceVertexEquiv Δ[0] Δ[1] (stdSimplex.δ i) := by
  rw [functionSpaceVertexEquiv_pre, Category.comp_id]

end SSet
