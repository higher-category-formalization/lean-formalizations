module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexFunctoriality
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Marked edges of a covariant mapping simplex

An edge is marked when its fiber coordinate at the first vertex is degenerate.
This is the covariant form of the mapping simplex marking in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L379-L386).
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

private def markedSimplex {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (x : (covariantMappingSimplex A) _⦋1⦌) : Prop :=
  x.2 ∈ (A.obj (x.1.toOrderHom 0)).degenerate 1

/-- The actual edges whose represented fiber coordinate is degenerate. -/
def covariantMappingSimplexMarkedEdges {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    Set ((Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A) :=
  {e | markedSimplex A (SSet.yonedaEquiv e)}

@[simp]
theorem covariantMappingSimplexMarkedEdges_yonedaEquiv_symm {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (f : ⦋1⦌ ⟶ ⦋n⦌) (x : (A.obj (f.toOrderHom 0)) _⦋1⦌) :
    SSet.yonedaEquiv.symm (⟨f, x⟩ : (covariantMappingSimplex A) _⦋1⦌) ∈
      covariantMappingSimplexMarkedEdges A ↔ x ∈ (A.obj (f.toOrderHom 0)).degenerate 1 := by
  let E : ((Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A) ≃ (covariantMappingSimplex A) _⦋1⦌ :=
    SSet.yonedaEquiv
  exact Iff.of_eq (congrArg (markedSimplex A) (E.apply_symm_apply ⟨f, x⟩))

set_option backward.isDefEq.respectTransparency false in
/-- Degenerate edges of the total mapping simplex belong to its marking. -/
theorem covariantMappingSimplexMarkedEdges_of_degenerate {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    {e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A}
    (h : SSet.yonedaEquiv e ∈ (covariantMappingSimplex A).degenerate 1) :
    e ∈ covariantMappingSimplexMarkedEdges A := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at h
  obtain ⟨i, v, hv⟩ := h
  change markedSimplex A (SSet.yonedaEquiv e)
  rw [← hv]
  obtain ⟨f, x⟩ := v
  exact SSet.degenerate_app_apply ((A.obj (f.toOrderHom 0)).σ_mem_degenerate i x)
    (A.map (covariantMappingSimplexFirstVertexMap (SimplexCategory.σ i).op f))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along a simplex operator preserves and reflects the marking. -/
theorem covariantMappingSimplexMap_mem_markedEdges_iff {m n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex (g.toOrderHom.toFunctor ⋙ A)) :
    e ≫ covariantMappingSimplexMap A g ∈ covariantMappingSimplexMarkedEdges A ↔
      e ∈ covariantMappingSimplexMarkedEdges (g.toOrderHom.toFunctor ⋙ A) := by
  change markedSimplex A (SSet.yonedaEquiv (e ≫ covariantMappingSimplexMap A g)) ↔
    markedSimplex (g.toOrderHom.toFunctor ⋙ A) (SSet.yonedaEquiv e)
  rw [SSet.yonedaEquiv_comp]
  generalize SSet.yonedaEquiv e = y
  rcases y with ⟨f, x⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The map from a natural transformation sends marked edges to marked edges. -/
theorem covariantMappingSimplexDiagramMap_mem_markedEdges {n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    (η : A ⟶ B) {e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A}
    (h : e ∈ covariantMappingSimplexMarkedEdges A) :
    e ≫ covariantMappingSimplexDiagramMap η ∈ covariantMappingSimplexMarkedEdges B := by
  change markedSimplex A (SSet.yonedaEquiv e) at h
  change markedSimplex B (SSet.yonedaEquiv (e ≫ covariantMappingSimplexDiagramMap η))
  rw [SSet.yonedaEquiv_comp]
  generalize SSet.yonedaEquiv e = y at h ⊢
  rcases y with ⟨f, x⟩
  exact SSet.degenerate_app_apply h (η.app (f.toOrderHom 0))

end LeanFormalizations.Quasicategories
