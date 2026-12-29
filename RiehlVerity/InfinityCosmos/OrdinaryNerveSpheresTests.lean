module

import RiehlVerity.InfinityCosmos.OrdinaryNerveSpheres
import Mathlib.CategoryTheory.SingleObj

/-!
Use the [single-object category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/SingleObj.lean)
by Yury Kudryashov (copyright 2019), Apache-2.0,
see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.OrdinaryNerveSpheresTests

open Quasicategories.OrdinaryNerveSpheres

private abbrev C := SingleObj ℕ

-- The three edges of this boundary are all labelled by 2. The diagonal
-- should be 4 if the boundary were to extend to a simplex.
private def bad : (∂Δ[2] : SSet.{0}) ⟶ nerve C where
  app d := ↾fun s ↦ {
    obj _ := SingleObj.star ℕ
    map {i j} _ := show ℕ from
      if stdSimplex.asOrderHom s.val i = stdSimplex.asOrderHom s.val j then 1 else 2
    map_id i := by simp; rfl
    map_comp {i j k} f g := by
      let r := stdSimplex.asOrderHom s.val
      have h : r i = r j ∨ r j = r k := by
        by_contra! e
        have a := lt_of_le_of_ne (r.monotone (leOfHom f)) e.1
        have b := lt_of_le_of_ne (r.monotone (leOfHom g)) e.2
        apply s.property
        intro x
        rcases (show x = r i ∨ x = r j ∨ x = r k by omega) with h | h | h
        · exact ⟨i, h.symm⟩
        · exact ⟨j, h.symm⟩
        · exact ⟨k, h.symm⟩
      change (if r i = r k then (1 : ℕ) else 2) =
        (if r j = r k then 1 else 2) * (if r i = r j then 1 else 2)
      rcases h with h | h <;> simp [h] }
  naturality _ _ _ := by rfl


private def label (e : ComposableArrows C 1) : ℕ := e.hom

private theorem negative : ¬ ∃ b : Δ[2] ⟶ nerve C, (boundary 2).ι ≫ b = bad := by
  intro h
  obtain ⟨x, y, z, f, g, p, q, r⟩ := (triangle bad).1 h
  have hf : 2 = (show ℕ from f) := congrArg label p
  have hg : 2 = (show ℕ from g) := congrArg label q
  have he : 2 = (show ℕ from g) * (show ℕ from f) := congrArg label r
  rw [← hf, ← hg] at he
  contradiction

private theorem square (s : ComposableArrows C 3) :
    (s.map' 0 1 ≫ s.map' 1 2) ≫ s.map' 2 3 = s.map' 0 1 ≫ s.map' 1 2 ≫ s.map' 2 3 := by
  have h := spine s (i := 0) (j := 3) (by decide)
  exact ((h _).1 (((SpineComposite.step 0).join (.step 1)).join (.step 2))).trans
    ((h _).1 ((SpineComposite.step 0).join ((SpineComposite.step 1).join (.step 2)))).symm

private theorem recover : IsIso (nerveAdjunction.unit.app (nerve C)) :=
  isIso_comparison (X := nerve C) (rigid_of_unique (unique_of_nerve C))

private theorem higher (a : (∂Δ[3] : SSet.{0}) ⟶ nerve C) :
    ∃! b : Δ[3] ⟶ nerve C, (boundary 3).ι ≫ b = a := sphere 0 a

end LeanFormalizations.OrdinaryNerveSpheresTests
