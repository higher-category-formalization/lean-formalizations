module

import LeanFormalizations.Quasicategories.TriangleBoundaryData
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

open CategoryTheory Limits SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.TriangleBoundaryDataTests

noncomputable section

private abbrev C := WalkingParallelPair
private abbrev Q : SSet.{0} := nerve C
private abbrev eF := nerve.edgeMk (C := C) (𝟙 WalkingParallelPair.zero)
private abbrev eG := nerve.edgeMk (C := C) WalkingParallelPairHom.left
private abbrev eH := nerve.edgeMk (C := C) WalkingParallelPairHom.right

private abbrev f : (Δ[1] : SSet.{0}) ⟶ Q := yonedaEquiv.symm eF.edge
private abbrev g : (Δ[1] : SSet.{0}) ⟶ Q := yonedaEquiv.symm eG.edge
private abbrev h : (Δ[1] : SSet.{0}) ⟶ Q := yonedaEquiv.symm eH.edge

-- A triangle boundary is allowed to have a long edge different from the
-- composite, as the printed definition requires.
private def triangle : TriangleBoundaryData Q :=
  ⟨f, g, h,
    by
      simp only [f, g, stdSimplex.δ_comp_yonedaEquiv_symm]
      have w : Q.δ 0 eF.edge = Q.δ 1 eG.edge :=
        (Edge.tgt_eq eF).trans (Edge.src_eq eG).symm
      exact congrArg
        (fun s : Q _⦋0⦌ ↦ (SSet.yonedaEquiv (X := Q) (n := ⦋0⦌)).symm s) w,
    by
      simp only [f, h, stdSimplex.δ_comp_yonedaEquiv_symm]
      have w : Q.δ 1 eF.edge = Q.δ 1 eH.edge :=
        (Edge.src_eq eF).trans (Edge.src_eq eH).symm
      exact congrArg
        (fun s : Q _⦋0⦌ ↦ (SSet.yonedaEquiv (X := Q) (n := ⦋0⦌)).symm s) w,
    by
      simp only [g, h, stdSimplex.δ_comp_yonedaEquiv_symm]
      have w : Q.δ 0 eG.edge = Q.δ 0 eH.edge :=
        (Edge.tgt_eq eG).trans (Edge.tgt_eq eH).symm
      exact congrArg
        (fun s : Q _⦋0⦌ ↦ (SSet.yonedaEquiv (X := Q) (n := ⦋0⦌)).symm s) w⟩

private def t : (∂Δ[2] : SSet.{0}) ⟶ Q :=
  (boundaryTriangleEquiv Q).symm triangle

private theorem tF : boundary.ι (2 : Fin 3) ≫ t = f := by
  have w := congrArg TriangleBoundaryData.f
    ((boundaryTriangleEquiv Q).apply_symm_apply triangle)
  change (boundaryTriangleEquiv Q t).f = f at w
  rwa [boundaryTriangleEquiv_first] at w

private theorem tG : boundary.ι (0 : Fin 3) ≫ t = g := by
  have w := congrArg TriangleBoundaryData.g
    ((boundaryTriangleEquiv Q).apply_symm_apply triangle)
  change (boundaryTriangleEquiv Q t).g = g at w
  rwa [boundaryTriangleEquiv_second] at w

private theorem tH : boundary.ι (1 : Fin 3) ≫ t = h := by
  have w := congrArg TriangleBoundaryData.h
    ((boundaryTriangleEquiv Q).apply_symm_apply triangle)
  change (boundaryTriangleEquiv Q t).h = h at w
  rwa [boundaryTriangleEquiv_long] at w

-- The actual two distinct parallel arrows appear on two of the original
-- boundary faces. The triangle exists but it is not a composable
-- two-simplex in this ordinary nerve.
example : (boundary.ι (2 : Fin 3) ≫ t = f) ∧
    (boundary.ι (0 : Fin 3) ≫ t = g) ∧
    (boundary.ι (1 : Fin 3) ≫ t = h) ∧
    ¬ ∃ s : (Δ[2] : SSet.{0}) ⟶ Q, (boundary 2).ι ≫ s = t := by
  refine ⟨tF, tG, tH, ?_⟩
  rintro ⟨s, hs⟩
  have hface (i : Fin 3) : stdSimplex.δ i ≫ s = boundary.ι i ≫ t := by
    rw [← boundary.ι_ι, Category.assoc, hs]
  let z := yonedaEquiv s
  have h₂ : Q.δ 2 z = eF.edge := by
    dsimp only [z]
    rw [← stdSimplex.yonedaEquiv_δ_comp, hface, tF, f, Equiv.apply_symm_apply]
  have h₀ : Q.δ 0 z = eG.edge := by
    dsimp only [z]
    rw [← stdSimplex.yonedaEquiv_δ_comp, hface, tG, g, Equiv.apply_symm_apply]
  have h₁ : Q.δ 1 z = eH.edge := by
    dsimp only [z]
    rw [← stdSimplex.yonedaEquiv_δ_comp, hface, tH, h, Equiv.apply_symm_apply]
  have w := (nerve.nonempty_compStruct_iff (𝟙 WalkingParallelPair.zero)
    WalkingParallelPairHom.left WalkingParallelPairHom.right).1
    ⟨Edge.CompStruct.mk z h₂ h₀ h₁⟩
  rw [Category.id_comp] at w
  exact (by decide : WalkingParallelPairHom.left ≠ WalkingParallelPairHom.right) w

private def pair : ComposablePairData Q := ⟨f, g, triangle.middle⟩
private def u : (Λ[2, 1] : SSet.{0}) ⟶ Q := (hornTwoOnePairEquiv Q).symm pair

-- The actual composable pair on the spine, with a nonidentity second arrow.
example : horn₂₁.ι₀₁ ≫ u = f ∧ horn₂₁.ι₁₂ ≫ u = g := by
  have w := (hornTwoOnePairEquiv Q).apply_symm_apply pair
  have wf := congrArg ComposablePairData.f w
  have wg := congrArg ComposablePairData.g w
  change (hornTwoOnePairEquiv Q u).f = f at wf
  change (hornTwoOnePairEquiv Q u).g = g at wg
  exact ⟨(hornTwoOnePairEquiv_first u).symm.trans wf,
    (hornTwoOnePairEquiv_second u).symm.trans wg⟩

end
end LeanFormalizations.Quasicategories.TriangleBoundaryDataTests
