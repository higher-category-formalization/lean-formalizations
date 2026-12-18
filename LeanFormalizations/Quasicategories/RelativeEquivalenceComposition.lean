module

public import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration

import LeanFormalizations.Quasicategories.CoherentCylinder
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Relative composition of equivalence edges

An inner fibration over a quasicategory lifts a prescribed triangle from
two composable equivalence edges. The lifted triangle lies in the
equivalence core. If the second base edge is degenerate, this gives a
composite over the exact first base edge, as needed to retain a prescribed
equivalence under restriction in HTT Lemma 2.4.6.3.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace SSet

/-- Lift a triangle with prescribed equivalence edges on its inner horn.
The long edge of the lift is an equivalence. -/
theorem exists_lift_triangle_of_equivalenceEdges {C D : SSet.{u}} [D.Quasicategory]
    (p : C ⟶ D) [InnerFibration p] (e f : (Δ[1] : SSet.{u}) ⟶ C)
    (t : (Δ[2] : SSet.{u}) ⟶ D)
    (he : stdSimplex.δ (2 : Fin 3) ≫ t = e ≫ p)
    (hf : stdSimplex.δ (0 : Fin 3) ≫ t = f ≫ p)
    (hMeet : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ f)
    (heInv : Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct)
    (hfInv : Nonempty (Edge.mk' (yonedaEquiv f)).InvStruct) :
    ∃ h : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (2 : Fin 3) ≫ h = e ∧ stdSimplex.δ (0 : Fin 3) ≫ h = f ∧ h ≫ p = t ∧
        Nonempty (Edge.mk' (yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ h))).InvStruct := by
  let : C.Quasicategory := quasicategory_of_innerFibration p
  let K := equivalenceCore C
  let e' := Subcomplex.lift e (by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, edge_mem_equivalenceCore_iff]
    exact heInv)
  let f' := Subcomplex.lift f (by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, edge_mem_equivalenceCore_iff]
    exact hfInv)
  have he' : e' ≫ K.ι = e := Subcomplex.lift_ι _ _
  have hf' : f' ≫ K.ι = f := Subcomplex.lift_ι _ _
  have hMeet' : stdSimplex.δ (0 : Fin 2) ≫ e' = stdSimplex.δ (1 : Fin 2) ≫ f' := by
    apply (cancel_mono K.ι).1
    simpa only [Category.assoc, he', hf'] using hMeet
  obtain ⟨a, h₀₁, h₁₂⟩ := horn₂₁.isPushout.exists_desc e' f' hMeet'
  let a' := a ≫ K.ι
  have h₀₁' : horn₂₁.ι₀₁ ≫ a' = e := by rw [← Category.assoc, h₀₁, he']
  have h₁₂' : horn₂₁.ι₁₂ ≫ a' = f := by rw [← Category.assoc, h₁₂, hf']
  have sq : CommSq a' (horn 2 1).ι p t := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, h₀₁', ← Category.assoc, horn.ι_ι, he]
    · rw [← Category.assoc, h₁₂', ← Category.assoc, horn.ι_ι, hf]⟩
  have hp := mem_innerFibrations p _ (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))
  obtain ⟨l⟩ := (hp.sq_hasLift sq).exists_lift
  have hMem := mem_equivalenceCore_of_horn l.l a l.fac_left
  let l' : (Δ[2] : SSet.{u}) ⟶ (K : SSet.{u}) :=
    Subcomplex.lift l.l (by rwa [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff])
  have hLong : (stdSimplex.δ (1 : Fin 3) ≫ l') ≫ K.ι = stdSimplex.δ (1 : Fin 3) ≫ l.l := by
    rw [Category.assoc, Subcomplex.lift_ι]
  refine ⟨l.l, ?_, ?_, l.fac_right, ?_⟩
  · rw [← horn.ι_ι_assoc (1 : Fin 3) (2 : Fin 3) (by decide), l.fac_left]
    exact h₀₁'
  · rw [← horn.ι_ι_assoc (1 : Fin 3) (0 : Fin 3) (by decide), l.fac_left]
    exact h₁₂'
  · apply edge_mem_equivalenceCore_iff.mp
    rw [← hLong, yonedaEquiv_comp]
    exact (yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ l')).2

/-- If the second edge lies over a degenerate edge at the target of the first,
their composite can be chosen to project to the exact first base edge. -/
theorem exists_comp_equivalenceEdges_of_degenerate_image {C D : SSet.{u}} [D.Quasicategory]
    (p : C ⟶ D) [InnerFibration p] (e f : (Δ[1] : SSet.{u}) ⟶ C)
    (hMeet : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ f)
    (hf : f ≫ p = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ e ≫ p)
    (heInv : Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct)
    (hfInv : Nonempty (Edge.mk' (yonedaEquiv f)).InvStruct) :
    ∃ h : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (2 : Fin 3) ≫ h = e ∧ stdSimplex.δ (0 : Fin 3) ≫ h = f ∧
        (stdSimplex.δ (1 : Fin 3) ≫ h) ≫ p = e ≫ p ∧
          Nonempty (Edge.mk' (yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ h))).InvStruct := by
  let t := stdSimplex.σ (1 : Fin 2) ≫ e ≫ p
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ t = e ≫ p := by
    dsimp only [t]
    rw [← Category.assoc, stdSimplex.δ_comp_σ_succ' (i := (1 : Fin 2)) (by decide),
      Category.id_comp]
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ t = f ≫ p := by
    dsimp only [t]
    have hFace : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
      stdSimplex.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)
    rw [← Category.assoc, hFace, Category.assoc]
    exact hf.symm
  obtain ⟨h, he', hf', hh, hInv⟩ := exists_lift_triangle_of_equivalenceEdges p e f t h₂ h₀
    hMeet heInv hfInv
  refine ⟨h, he', hf', ?_, hInv⟩
  rw [Category.assoc, hh, show t = stdSimplex.σ (1 : Fin 2) ≫ e ≫ p from rfl,
    ← Category.assoc, stdSimplex.δ_comp_σ_self' (i := (1 : Fin 2)) (by decide), Category.id_comp]

open MonoidalCategory CartesianMonoidalCategory in
-- Move first in the base of a coherent cylinder and then in its fiber.
example :
    let J := coherentIso.{u}
    let p := fst J J
    let j : (Δ[1] : SSet.{u}) ⟶ J := yonedaEquiv.symm coherentIso.hom.edge
    let e := j ≫ lift (𝟙 J) (SSet.const coherentIso.x₀ : J ⟶ J)
    let f := j ≫ lift (SSet.const coherentIso.x₁ : J ⟶ J) (𝟙 J)
    ∃ h : (Δ[2] : SSet.{u}) ⟶ J ⊗ J,
      stdSimplex.δ (2 : Fin 3) ≫ h = e ∧ stdSimplex.δ (0 : Fin 3) ≫ h = f ∧
        (stdSimplex.δ (1 : Fin 3) ≫ h) ≫ p = j ∧
          Nonempty (Edge.mk' (yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ h))).InvStruct := by
  intro J p j e f
  have hp := coherentIso.rlp_cylinder_fst J
  let : J.Quasicategory := inferInstanceAs coherentIso.{u}.Quasicategory
  let : InnerFibration p := ⟨fun _ _ k hk ↦ hp k (innerHornInclusions_le_monomorphisms k hk)⟩
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ j = SSet.const coherentIso.x₀ := by
    rw [show j = yonedaEquiv.symm coherentIso.hom.edge from rfl,
      stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, yonedaEquiv_symm_zero]
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ j = SSet.const coherentIso.x₁ := by
    rw [show j = yonedaEquiv.symm coherentIso.hom.edge from rfl,
      stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, yonedaEquiv_symm_zero]
  have hMeet : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ f := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [e, f, SSet.comp_const, hTarget]
    · simp [e, f, SSet.comp_const, hSource]
  have he : e ≫ p = j := by simp [e, p]
  have hf : f ≫ p = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ e ≫ p := by
    rw [he, hTarget, SSet.comp_const]
    simp [f, p, SSet.comp_const]
  have jInv : Nonempty (Edge.mk' (yonedaEquiv j)).InvStruct :=
    ⟨coherentIso.invStructHom.ofEq ((Equiv.apply_symm_apply _ _).symm)⟩
  obtain ⟨inv⟩ := jInv
  have heInv : Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct := by
    dsimp only [e]
    rw [yonedaEquiv_comp]
    exact ⟨(inv.map (lift (𝟙 J) (SSet.const coherentIso.x₀ : J ⟶ J))).ofEq rfl⟩
  have hfInv : Nonempty (Edge.mk' (yonedaEquiv f)).InvStruct := by
    dsimp only [f]
    rw [yonedaEquiv_comp]
    exact ⟨(inv.map (lift (SSet.const coherentIso.x₁ : J ⟶ J) (𝟙 J))).ofEq rfl⟩
  obtain ⟨h, h₂, h₀, hLong, hInv⟩ :=
    exists_comp_equivalenceEdges_of_degenerate_image p e f hMeet hf heInv hfInv
  exact ⟨h, h₂, h₀, hLong.trans he, hInv⟩

end SSet
