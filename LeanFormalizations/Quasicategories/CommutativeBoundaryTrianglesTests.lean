module

import LeanFormalizations.Quasicategories.CommutativeBoundaryTriangles
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Tactic.FinCases

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.CommutativeBoundaryTrianglesTests

noncomputable section

-- Two actual nonidentity consecutive edges in the three-object ordered
-- category, not an identity-only composition or a terminal target.
private abbrev Q := nerve (Fin 3)
private abbrev f : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
private abbrev g : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
private abbrev h : (0 : Fin 3) ⟶ 2 := homOfLE (by decide)
private abbrev first := nerve.edgeMk f
private abbrev second := nerve.edgeMk g
private abbrev long := nerve.edgeMk h

private def d : Edge.CompStruct first second long :=
  Classical.choice ((nerve.nonempty_compStruct_iff f g h).2 (Subsingleton.elim _ _))

private abbrev c : (Δ[2] : SSet.{0}) ⟶ Q := SSet.yonedaEquiv.symm d.simplex
private abbrev t : (∂Δ[2] : SSet.{0}) ⟶ Q := (boundary 2).ι ≫ c

private theorem ht₂ : boundary.ι (2 : Fin 3) ≫ t = SSet.yonedaEquiv.symm first.edge := by
  simpa only [t, c, ← Category.assoc, boundary.ι_ι] using d.δ_two_yonedaEquiv_symm

private theorem ht₀ : boundary.ι (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm second.edge := by
  simpa only [t, c, ← Category.assoc, boundary.ι_ι] using d.δ_zero_yonedaEquiv_symm

private theorem ht₁ : boundary.ι (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm long.edge := by
  simpa only [t, c, ← Category.assoc, boundary.ι_ι] using d.δ_one_yonedaEquiv_symm

-- The reverse function keeps the original chosen filler, the forward
-- function keeps the original two-simplex, and the full boundary (not
-- just two of its edges) is preserved.
example :
    let E := boundaryTriangleFillersEquivCompStruct (e₀₁ := first) (e₁₂ := second) (e₀₂ := long) t ht₂ ht₀ ht₁
    (E.symm d).1 = c ∧
      (E ⟨c, rfl⟩).simplex = d.simplex ∧
      (boundary 2).ι ≫ (E.symm d).1 = t := by
  dsimp only
  refine ⟨boundaryTriangleFillersEquivCompStruct_symm_val (e₀₁ := first) (e₁₂ := second) (e₀₂ := long) t ht₂ ht₀ ht₁ d, ?_, ?_⟩
  · exact (boundaryTriangleFillersEquivCompStruct_simplex
      (e₀₁ := first) (e₁₂ := second) (e₀₂ := long) t ht₂ ht₀ ht₁ ⟨c, rfl⟩).trans
      ((SSet.yonedaEquiv (X := Q) (n := ⦋2⦌)).apply_symm_apply d.simplex)
  · exact ((boundaryTriangleFillersEquivCompStruct (e₀₁ := first) (e₁₂ := second) (e₀₂ := long) t ht₂ ht₀ ht₁).symm d).2

example : IsCommutativeBoundaryTriangle t :=
  (isCommutativeBoundaryTriangle_iff_nonempty_compStruct (e₀₁ := first) (e₁₂ := second) (e₀₂ := long) t ht₂ ht₀ ht₁).2 ⟨d⟩

example : ∃ t' : (∂Δ[2] : SSet.{0}) ⟶ Q,
    (boundary.ι (2 : Fin 3) ≫ t' = SSet.yonedaEquiv.symm first.edge) ∧
    (boundary.ι (0 : Fin 3) ≫ t' = SSet.yonedaEquiv.symm second.edge) ∧
    (boundary.ι (1 : Fin 3) ≫ t' = SSet.yonedaEquiv.symm long.edge) ∧
    IsCommutativeBoundaryTriangle t' :=
  (nonempty_compStruct_iff_exists_commutativeBoundaryTriangle (e₀₁ := first) (e₁₂ := second) (e₀₂ := long)).1 ⟨d⟩

-- The same literal boundary is not commutative when its target is the
-- raw boundary itself. If it filled, its three fixed edges would force
-- the induced endomorphism of the standard two-simplex to be the identity,
-- contradicting the missing top simplex.
private abbrev B : SSet.{0} := ∂Δ[2]

private theorem boundaryIdentity_not_commutative :
    ¬ IsCommutativeBoundaryTriangle (𝟙 B) := by
  rintro ⟨r, hr⟩
  let m : (Δ[2] : SSet.{0}) ⟶ Δ[2] := r ≫ (boundary 2).ι
  let k := stdSimplex.preimage m
  have hk : stdSimplex.map k = m := stdSimplex.map_preimage m
  have hδ (i : Fin 3) : SimplexCategory.δ i ≫ k = SimplexCategory.δ i := by
    apply stdSimplex.{0}.map_injective
    rw [Functor.map_comp, hk]
    change stdSimplex.δ i ≫ m = stdSimplex.δ i
    calc
      stdSimplex.δ i ≫ m =
          boundary.ι i ≫ ((boundary 2).ι ≫ r) ≫ (boundary 2).ι := by
            simp only [m, ← Category.assoc, boundary.ι_ι]
      _ = stdSimplex.δ i := by simp only [hr, Category.id_comp, boundary.ι_ι]
  have k₀ : k.toOrderHom 0 = 0 :=
    congrArg (fun a : ⦋1⦌ ⟶ ⦋2⦌ ↦ a.toOrderHom 0) (hδ 2)
  have k₁ : k.toOrderHom 1 = 1 :=
    congrArg (fun a : ⦋1⦌ ⟶ ⦋2⦌ ↦ a.toOrderHom 1) (hδ 2)
  have k₂ : k.toOrderHom 2 = 2 :=
    congrArg (fun a : ⦋1⦌ ⟶ ⦋2⦌ ↦ a.toOrderHom 1) (hδ 0)
  have hk' : k = 𝟙 _ := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    fin_cases i
    · exact k₀
    · exact k₁
    · exact k₂
  have hm : m = 𝟙 _ := by
    rw [← hk, hk']
    exact CategoryTheory.Functor.map_id SSet.stdSimplex.{0} ⦋2⦌
  let z : (Δ[2] : SSet.{0}) _⦋2⦌ := stdSimplex.objMk .id
  let w : B _⦋2⦌ := r.app (op ⦋2⦌) z
  have e : w.val = z :=
    congrArg (fun a : (Δ[2] : SSet.{0}) ⟶ Δ[2] ↦ a.app (op ⦋2⦌) z) hm
  apply stdSimplex.notMem_boundary.{0} 2
  change z ∈ (boundary 2).obj _
  rw [← e]
  exact w.property

private abbrev bA : B _⦋1⦌ := SSet.yonedaEquiv (boundary.ι (2 : Fin 3))
private abbrev bB : B _⦋1⦌ := SSet.yonedaEquiv (boundary.ι (0 : Fin 3))
private abbrev bC : B _⦋1⦌ := SSet.yonedaEquiv (boundary.ι (1 : Fin 3))
private abbrev v₀ := B.δ 1 bA
private abbrev v₁ := B.δ 0 bA
private abbrev v₂ := B.δ 0 bB

-- All three original edges are actually present in the negative target.
private def bFirst : B.Edge v₀ v₁ := Edge.mk bA rfl rfl
private def bSecond : B.Edge v₁ v₂ :=
  Edge.mk bB (by
    apply Subtype.ext
    apply stdSimplex.ext
    intro j
    fin_cases j; rfl) rfl
private def bLong : B.Edge v₀ v₂ :=
  Edge.mk bC (by
    apply Subtype.ext
    apply stdSimplex.ext
    intro j
    fin_cases j; rfl) (by
    apply Subtype.ext
    apply stdSimplex.ext
    intro j
    fin_cases j; rfl)

private theorem hb₂ :
    boundary.ι (2 : Fin 3) ≫ 𝟙 B = SSet.yonedaEquiv.symm bFirst.edge := by
  rw [Category.comp_id]
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm

private theorem hb₀ :
    boundary.ι (0 : Fin 3) ≫ 𝟙 B = SSet.yonedaEquiv.symm bSecond.edge := by
  rw [Category.comp_id]
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm

private theorem hb₁ :
    boundary.ι (1 : Fin 3) ≫ 𝟙 B = SSet.yonedaEquiv.symm bLong.edge := by
  rw [Category.comp_id]
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm

example : ¬ Nonempty (Edge.CompStruct bFirst bSecond bLong) :=
  fun h' ↦ boundaryIdentity_not_commutative
    ((isCommutativeBoundaryTriangle_iff_nonempty_compStruct (e₀₁ := bFirst) (e₁₂ := bSecond) (e₀₂ := bLong) (𝟙 B) hb₂ hb₀ hb₁).2 h')

end

end LeanFormalizations.Quasicategories.CommutativeBoundaryTrianglesTests
