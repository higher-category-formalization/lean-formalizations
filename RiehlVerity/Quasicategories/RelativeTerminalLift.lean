module

public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.Isofibrations
public import LeanFormalizations.Quasicategories.HornBoundaryPushout

/-!
# A relative universal property of terminal objects

Riehl–Verity, [*Homotopy coherent adjunctions*, Lemma 4.3.5, pp.842–843](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=41).
Fill the boundary upstairs, duplicate the last vertex, and replace the
penultimate face downstairs by the prescribed simplex. Filling the
resulting sphere downstairs gives an inner lifting problem upstairs.
The missing face solves both original equations.

Mathlib [inner horns](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/InnerFibration.lean#L32-L76)
by Jack McKoen (copyright (c) 2026) and
[boundaries](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L153-L183)
by Johan Commelin, Kim Morrison and Adam Topaz (copyright (c) 2021 Kim Morrison).
All rights reserved. Mathlib is licensed under Apache-2.0 (see
`LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under MIT OR Apache-2.0.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {E B : SSet.{u}}

/-- Only the specified final vertex and its image need to be final.
The lifting step uses the penultimate inner horn. -/
theorem relative_final_lift (p : E ⟶ B) [InnerFibration p] {n : ℕ}
    (u : (∂Δ[n + 1] : SSet) ⟶ E) (v : Δ[n + 1] ⟶ B)
    (e : u ≫ p = (boundary (n + 1)).ι ≫ v)
    (h : IsFinal E (u.app (op ⦋0⦌) (boundaryLastVertex n)))
    (k : IsFinal B (p.app (op ⦋0⦌) (u.app (op ⦋0⦌) (boundaryLastVertex n)))) :
    ∃ l : Δ[n + 1] ⟶ E, (boundary (n + 1)).ι ≫ l = u ∧ l ≫ p = v := by
  obtain ⟨w, hw⟩ := h n u rfl
  let j := Fin.last (n + 1)
  let i := j.castSucc
  let H := (horn.{u} (n + 2) i).ι
  let g := H ≫ stdSimplex.σ j ≫ w
  have gu : missingFaceBoundary i ≫ g = u := by
    dsimp only [g, H, i]
    rw [missingFaceBoundary_comp_assoc, stdSimplex.δ_comp_σ_self_assoc, hw]
  let sq := hornBoundary_isPushout.{u} i
  have compat : missingFaceBoundary i ≫ g ≫ p = (boundary (n + 1)).ι ≫ v := by
    rw [← Category.assoc, gu, e]
  let b := sq.desc (g ≫ p) v compat
  have bv : boundary.ι i ≫ b = v := sq.inr_desc _ _ _
  have last : (boundary.ι.{u} i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      boundaryLastVertex (n + 1) := by
    apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    change i.succAbove (Fin.last (n + 1)) = Fin.last (n + 2)
    exact Fin.succAbove_ne_last_last (Fin.castSucc_ne_last j)
  have bk : b.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) =
      p.app (op ⦋0⦌) (u.app (op ⦋0⦌) (boundaryLastVertex n)) := by
    rw [← last]
    have hb := ConcreteCategory.congr_hom (congr_app bv (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm j)
    exact hb.trans (ConcreteCategory.congr_hom (congr_app e.symm (op ⦋0⦌)) (boundaryLastVertex n))
  obtain ⟨q, hq⟩ := k (n + 1) b bk
  have lift : CommSq g H p q := by
    constructor
    change g ≫ p = (horn (n + 2) i).ι ≫ q
    rw [← hornBoundaryInclusion_comp_assoc i, hq]
    exact (sq.inl_desc _ _ _).symm
  have hi : 0 < i := Nat.succ_pos n
  have hj : i < Fin.last (n + 2) := Fin.castSucc_lt_last j
  obtain ⟨d⟩ := (((mem_innerFibrations p) H
    (horn_ι_mem_innerHornInclusions hi hj)).sq_hasLift lift).exists_lift
  refine ⟨stdSimplex.δ i ≫ d.l, ?_, ?_⟩
  · rw [← Category.assoc, ← missingFaceBoundary_comp, Category.assoc, d.fac_left, gu]
  · rw [Category.assoc, d.fac_right, ← boundary.ι_ι, Category.assoc, hq, bv]

/-- Lemma 4.3.5 for a terminal-preserving isofibration, in every positive
dimension, retaining the given simplex in the base. -/
theorem relative_terminal_lift (p : E ⟶ B) (hp : quasicategoryIsofibrations p)
    (preserves : ∀ x, IsFinal E x → IsFinal B (p.app (op ⦋0⦌) x)) {n : ℕ}
    (u : (∂Δ[n + 1] : SSet) ⟶ E) (v : Δ[n + 1] ⟶ B)
    (e : u ≫ p = (boundary (n + 1)).ι ≫ v)
    (h : IsFinal E (u.app (op ⦋0⦌) (boundaryLastVertex n))) :
    ∃ l : Δ[n + 1] ⟶ E, (boundary (n + 1)).ι ≫ l = u ∧ l ≫ p = v := by
  let := ((quasicategoryIsofibrations_iff p).mp hp).1
  exact relative_final_lift p u v e h (preserves _ h)

end LeanFormalizations.Quasicategories
