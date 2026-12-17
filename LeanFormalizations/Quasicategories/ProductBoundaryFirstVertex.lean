module

public import LeanFormalizations.Quasicategories.InitialObjects

import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Lifting a product boundary from its first-vertex slice

A simplex outside the product boundary surjects onto the standard simplex in
its second coordinate, so its first vertex is on the original first-vertex
slice. This makes it possible to extend by the relative skeleton while using
only the specified positive-dimensional boundary lifts.

This is the skeletal extension in the proof of
[HTT 2.4.4.9(2), April 9, 2017, printed p. 134](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=152).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet
open SSet.relativeCellComplexOfMono

private theorem hasLift_of_firstVertices_of_cells
    {K L X S : SSet.{u}} {i : K ⟶ L} [Mono i] {p : X ⟶ S} {f : K ⟶ X} {g : L ⟶ S}
    (sq : CommSq f i p g) (P : X _⦋0⦌ → Prop)
    (onto : Function.Surjective (i.app (op ⦋0⦌)))
    (first : ∀ (d : ℕ) (c : Cell i (d + 1)), ∃ a : K _⦋0⦌,
      i.app (op ⦋0⦌) a = c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∧
        P (f.app (op ⦋0⦌) a))
    (fill : ∀ (d : ℕ) {b : (∂Δ[d + 1] : SSet.{u}) ⟶ X} {v : (Δ[d + 1] : SSet.{u}) ⟶ S}
      (s : CommSq b (boundary (d + 1)).ι p v),
      P (b.app (op ⦋0⦌) (boundaryFirstVertex d)) → s.HasLift) :
    sq.HasLift := by
  let cells := relativeCellComplexOfMono i
  let inc (d : ℕ) : (skeletonOfMono i d : SSet.{u}) ⟶ L := (skeletonOfMono i d).ι
  let old (d : ℕ) : K ⟶ (skeletonOfMono i d : SSet.{u}) :=
    Subcomplex.toRange i ≫ Subcomplex.homOfLE le_sup_left
  have old_inc (d : ℕ) : old d ≫ inc d = i := rfl
  have old_step (d : ℕ) : old d ≫ r i d = old (d + 1) := rfl
  let Stage (d : ℕ) :=
    { h : (skeletonOfMono i d : SSet.{u}) ⟶ X // h ≫ p = inc d ≫ g ∧ old d ≫ h = f }
  let isoBot : (skeletonOfMono i 0 : SSet.{u}) ≅ K := cells.isoBot
  have isoBot_inc : isoBot.inv ≫ inc 0 = i := cells.fac
  have old_zero : old 0 = isoBot.inv :=
    (cancel_mono (inc 0)).1 ((old_inc 0).trans isoBot_inc.symm)
  let start : Stage 0 := ⟨isoBot.hom ≫ f, by
    refine ⟨?_, ?_⟩
    · calc
        (isoBot.hom ≫ f) ≫ p = isoBot.hom ≫ i ≫ g := by rw [Category.assoc, sq.w]
        _ = isoBot.hom ≫ (isoBot.inv ≫ inc 0) ≫ g :=
          congrArg (fun k : K ⟶ L ↦ isoBot.hom ≫ k ≫ g) isoBot_inc.symm
        _ = inc 0 ≫ g := by rw [← Category.assoc, Iso.hom_inv_id_assoc]
    · rw [old_zero, Iso.inv_hom_id_assoc]⟩
  have advance (d : ℕ) (prev : Stage d) : ∃ next : Stage (d + 1),
      r i d ≫ next.val = prev.val := by
    have lifts (c : Cell i d) : ∃ h : (Δ[d] : SSet.{u}) ⟶ X,
        (boundary d).ι ≫ h = c.ιSigmaBoundary ≫ t i d ≫ prev.val ∧
          h ≫ p = c.map ≫ g := by
      cases d with
      | zero => exact (c.notMem (onto c.simplex)).elim
      | succ n =>
        let hBoundary := c.ιSigmaBoundary ≫ t i (n + 1)
        have boundary_inc : hBoundary ≫ inc (n + 1) = (boundary (n + 1)).ι ≫ c.map := by
          dsimp only [hBoundary, inc]
          rw [Category.assoc, c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι]
        let s : CommSq (hBoundary ≫ prev.val) (boundary (n + 1)).ι p (c.map ≫ g) := ⟨by
          rw [Category.assoc, prev.property.1, ← Category.assoc, boundary_inc, Category.assoc]⟩
        obtain ⟨a, ha, hP⟩ := first n c
        have atFirst : hBoundary.app (op ⦋0⦌) (boundaryFirstVertex n) =
            (old (n + 1)).app (op ⦋0⦌) a := by
          apply Subtype.ext
          change (hBoundary ≫ inc (n + 1)).app (op ⦋0⦌) (boundaryFirstVertex n) =
            (old (n + 1) ≫ inc (n + 1)).app (op ⦋0⦌) a
          rw [old_inc, ha, boundary_inc]
          rfl
        have hp : P ((hBoundary ≫ prev.val).app (op ⦋0⦌) (boundaryFirstVertex n)) := by
          change P (prev.val.app (op ⦋0⦌) (hBoundary.app (op ⦋0⦌) (boundaryFirstVertex n)))
          rw [atFirst]
          exact (ConcreteCategory.congr_hom (congr_app prev.property.2 (op ⦋0⦌)) a).symm ▸ hP
        let := fill n s hp
        exact ⟨s.lift, s.fac_left, s.fac_right⟩
    choose cellLift hl hr using lifts
    let attached := Sigma.desc cellLift
    have hw : t i d ≫ prev.val = l i d ≫ attached := by
      ext c : 1
      rw [c.ι_l_assoc, Sigma.ι_comp_desc]
      exact (hl c).symm
    let next := (isPushout i d).desc prev.val attached hw
    have hprev : r i d ≫ next = prev.val := (isPushout i d).inl_desc _ _ _
    refine ⟨⟨next, ?_, ?_⟩, hprev⟩
    · apply (isPushout i d).hom_ext
      · rw [← Category.assoc, hprev, prev.property.1]
        rfl
      · rw [← Category.assoc, (isPushout i d).inr_desc]
        ext c : 1
        rw [Sigma.ι_comp_desc_assoc, c.ι_b_ι_assoc]
        exact hr c
    · rw [← old_step, Category.assoc, hprev, prev.property.2]
  let build : ∀ d : ℕ, Stage d :=
    Nat.rec start (fun d prev ↦ (advance d prev).choose)
  let c : Cocone cells.F := ⟨X, NatTrans.ofSequence (fun d ↦ (build d).val) (by
    intro d
    change r i d ≫ (build (d + 1)).val = (build d).val ≫ 𝟙 X
    rw [Category.comp_id]
    exact (advance d (build d)).choose_spec)⟩
  let h := cells.isColimit.desc c
  have stage (d : ℕ) : inc d ≫ h = (build d).val := cells.isColimit.fac c d
  refine CommSq.HasLift.mk' ⟨h, ?_, ?_⟩
  · rw [← old_inc 0, Category.assoc, stage, (build 0).property.2]
  · apply cells.isColimit.hom_ext
    intro d
    change inc d ≫ h ≫ p = inc d ≫ g
    rw [← Category.assoc, stage]
    exact (build d).property.1

/-- A positive-dimensional product boundary square lifts if its original first-vertex
slice lies in the predicate on vertices for which the map lifts positive boundaries. -/
theorem hasLift_productBoundary_of_firstVertex
    {A X S : SSet.{u}} {p : X ⟶ S} (n : ℕ)
    {f : A ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X} {g : A ⊗ (Δ[n + 1] : SSet.{u}) ⟶ S}
    (sq : CommSq f (A ◁ (boundary (n + 1)).ι) p g) (P : X _⦋0⦌ → Prop)
    (first : ∀ a : A _⦋0⦌, P (f.app (op ⦋0⦌) (a, boundaryFirstVertex n)))
    (fill : ∀ (d : ℕ) {b : (∂Δ[d + 1] : SSet.{u}) ⟶ X} {v : (Δ[d + 1] : SSet.{u}) ⟶ S}
      (s : CommSq b (boundary (d + 1)).ι p v),
      P (b.app (op ⦋0⦌) (boundaryFirstVertex d)) → s.HasLift) :
    sq.HasLift := by
  let i := A ◁ (boundary (n + 1)).ι
  let : Mono i := inferInstanceAs (Mono ((tensorLeft A).map (boundary (n + 1)).ι))
  refine hasLift_of_firstVertices_of_cells sq P ?_ ?_ fill
  · rintro ⟨a, s⟩
    have hs : s ∈ (∂Δ[n + 1]).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
      trivial
    exact ⟨(a, ⟨s, hs⟩), rfl⟩
  · intro d c
    rcases hs : c.simplex with ⟨a, s⟩
    have onto : Function.Surjective (stdSimplex.asOrderHom s) := by
      by_contra h
      apply c.notMem
      refine ⟨(a, ⟨s, h⟩), ?_⟩
      rw [hs]
      rfl
    obtain ⟨k, hk⟩ := onto 0
    have hzero : s 0 = 0 := le_antisymm
      (hk ▸ stdSimplex.monotone_apply s (Fin.zero_le k)) (Fin.zero_le _)
    let a₀ := A.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0).op a
    refine ⟨(a₀, boundaryFirstVertex n), ?_, first a₀⟩
    change (a₀, stdSimplex.obj₀Equiv.symm 0) = c.map.app _ (stdSimplex.obj₀Equiv.symm 0)
    rw [show stdSimplex.obj₀Equiv.symm 0 =
      stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0) from rfl,
      yonedaEquiv_symm_app_objEquiv_symm, hs]
    apply Prod.ext
    · rfl
    · apply stdSimplex.ext
      intro j
      fin_cases j
      exact hzero.symm

end LeanFormalizations.Quasicategories
