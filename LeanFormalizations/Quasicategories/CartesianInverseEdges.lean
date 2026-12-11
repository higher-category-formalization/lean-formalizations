module

public import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
public import LeanFormalizations.Quasicategories.Isofibrations

import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses

/-!
# Cartesian edges with inverse triangles

An invertible edge is cartesian for an inner fibration over a quasicategory.
For the converse with invertible image, a marked last outer two-horn
constructs the backward edge and the first inverse triangle. The remaining
triangle is the missing face of a marked last outer three-horn.

[HTT Proposition 2.4.1.5 and Corollary 2.4.1.6](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L80-L101)
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem lastOuterHornFinalEdge_one' :
    lastOuterHornFinalEdge.{u} 1 = stdSimplex.δ (0 : Fin 3) ≫ horn.ι (3 : Fin 4) 0 (by decide) := by
  apply (cancel_mono (horn 3 (3 : Fin 4)).ι).1
  refine (lastOuterHornFinalEdge_comp_inclusion 1).trans ?_
  rw [Category.assoc, horn.ι_ι]
  change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.δ (0 : Fin 4))
  rw [← Functor.map_comp]
  apply congrArg stdSimplex.map
  ext i : 3
  fin_cases i <;> decide

private theorem triangleFacesCompatible {X : SSet.{u}} {x y : X _⦋0⦌}
    (f : Edge x y) (g : Edge y x) (c : Edge.CompStruct g f (Edge.id y)) :
    horn.IsCompatible (i := (3 : Fin 4)) (fun j _ ↦ yonedaEquiv.symm
      (if j = 0 then c.simplex else if j = 1 then (Edge.CompStruct.idComp f).simplex
        else (Edge.CompStruct.compId f).simplex)) := by
  rw [horn.isCompatible_iff]
  intro j k hj hk hjk
  fin_cases j <;> fin_cases k <;>
    try solve | exact (hj rfl).elim | exact (hk rfl).elim | exfalso; revert hjk; decide
  · change stdSimplex.δ 0 ≫ yonedaEquiv.symm c.simplex =
      stdSimplex.δ 0 ≫ yonedaEquiv.symm (Edge.CompStruct.idComp f).simplex
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      c.d₀, (Edge.CompStruct.idComp f).d₀]
  · change stdSimplex.δ 1 ≫ yonedaEquiv.symm c.simplex =
      stdSimplex.δ 0 ≫ yonedaEquiv.symm (Edge.CompStruct.compId f).simplex
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      c.d₁, (Edge.CompStruct.compId f).d₀]
  · change stdSimplex.δ 1 ≫ yonedaEquiv.symm (Edge.CompStruct.idComp f).simplex =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm (Edge.CompStruct.compId f).simplex
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      (Edge.CompStruct.idComp f).d₁, (Edge.CompStruct.compId f).d₁]

/-- A cartesian edge with invertible image has both inverse triangles. -/
theorem invStruct_of_cartesian_of_map {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) {x y : X _⦋0⦌} (f : Edge x y)
    (hc : IsCartesianEdge p (yonedaEquiv.symm f.edge)) (h : Nonempty (f.map p).InvStruct) :
    Nonempty f.InvStruct := by
  obtain ⟨inv⟩ := h
  obtain ⟨g, ⟨c⟩, -⟩ := exists_backwardEdge_of_lift_markedHorn₂₂ p f
    (fun sq hf ↦ (isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 hc 0 sq
      (by rwa [lastOuterHornFinalEdge_zero_eq]))
    inv.invHomId.simplex inv.invHomId.d₀
    (inv.invHomId.d₁.trans (σ_naturality_apply p 0 y).symm)
  let hc' := triangleFacesCompatible f g c
  let a := hc'.desc
  have f₀ : horn.ι (3 : Fin 4) 0 (by decide) ≫ a = yonedaEquiv.symm c.simplex := by
    simpa only [a, ite_true] using hc'.ι_desc 0 (by decide)
  have f₁ : horn.ι (3 : Fin 4) 1 (by decide) ≫ a =
      yonedaEquiv.symm (Edge.CompStruct.idComp f).simplex := by
    simpa only [a, show (1 : Fin 4) ≠ 0 by decide, ite_false, ite_true] using hc'.ι_desc 1 (by decide)
  have f₂ : horn.ι (3 : Fin 4) 2 (by decide) ≫ a =
      yonedaEquiv.symm (Edge.CompStruct.compId f).simplex := by
    simpa only [a, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ite_false]
      using hc'.ι_desc 2 (by decide)
  have he : lastOuterHornFinalEdge 1 ≫ a = yonedaEquiv.symm f.edge := by
    rw [lastOuterHornFinalEdge_one', Category.assoc, f₀,
      stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀]
  have hb : Nonempty (Edge.mk' (yonedaEquiv (lastOuterHornFinalEdge 1 ≫ (a ≫ p)))).InvStruct := by
    rw [← Category.assoc, he, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ⟨inv.ofEq rfl⟩
  obtain ⟨b, hba⟩ := exists_lastOuterHornExtension_of_invStruct 1 (a ≫ p) hb
  let sq : CommSq a Λ[3, (3 : Fin 4)].ι p b := ⟨hba.symm⟩
  obtain ⟨l⟩ : Nonempty sq.LiftStruct := ((isCartesianEdge_iff_hasLift_lastOuterHorn p (yonedaEquiv.symm f.edge)).1
    hc 1 sq he).exists_lift
  let t := yonedaEquiv l.l
  have ht₀ : X.δ 0 t = c.simplex := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (3 : Fin 4) 0 (by decide),
      l.fac_left, f₀, Equiv.apply_symm_apply]
  have ht₁ : X.δ 1 t = (Edge.CompStruct.idComp f).simplex := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (3 : Fin 4) 1 (by decide),
      l.fac_left, f₁, Equiv.apply_symm_apply]
  have ht₂ : X.δ 2 t = (Edge.CompStruct.compId f).simplex := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (3 : Fin 4) 2 (by decide),
      l.fac_left, f₂, Equiv.apply_symm_apply]
  refine ⟨⟨g, Edge.CompStruct.mk (X.δ 3 t) ?_ ?_ ?_, c⟩⟩
  · exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) t).trans
      ((congrArg _ ht₂).trans (Edge.CompStruct.compId f).d₂)
  · exact (δ_comp_δ_apply (i := 0) (j := 2) (by decide) t).trans
      ((congrArg _ ht₀).trans c.d₂)
  · exact (δ_comp_δ_apply (i := 1) (j := 2) (by decide) t).trans
      ((congrArg _ ht₁).trans (Edge.CompStruct.idComp f).d₂)

/-- An edge with both inverse triangles is cartesian along an inner fibration
over a quasicategory. -/
theorem isCartesianEdge_of_invStruct {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X)
    (h : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) : IsCartesianEdge p e := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn p e).2
  intro n d c sq he
  exact hasLift_lastOuterHorn_of_invStruct p n sq
    ⟨h.some.ofEq (congrArg SSet.yonedaEquiv he.symm)⟩

/-- Along an inner fibration over a quasicategory, invertibility is equivalent
to being cartesian with invertible image. -/
theorem invStruct_iff_isCartesianEdge_and_invStruct_map {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] {x y : X _⦋0⦌} (f : Edge x y) :
    Nonempty f.InvStruct ↔
      IsCartesianEdge p (yonedaEquiv.symm f.edge) ∧ Nonempty (f.map p).InvStruct := by
  constructor
  · rintro ⟨I⟩
    exact ⟨isCartesianEdge_of_invStruct p _
      ⟨I.ofEq (Equiv.apply_symm_apply yonedaEquiv f.edge).symm⟩, ⟨I.map p⟩⟩
  · rintro ⟨hf, hmap⟩
    exact invStruct_of_cartesian_of_map p f hf hmap

open CategoryTheory.Limits in
/-- Over a terminal simplicial set the cartesian edges of a quasicategory
are precisely the edges with inverse triangles. -/
theorem isCartesianEdge_iff_invStruct_of_isTerminal {X Y : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ Y) (hY : IsTerminal Y) {x y : X _⦋0⦌} (f : Edge x y) :
    IsCartesianEdge p (yonedaEquiv.symm f.edge) ↔ Nonempty f.InvStruct := by
  let : Y.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 Y) hY).2
    ⟨innerFibrations.of_isIso _⟩
  let : InnerFibration p := (quasicategory_iff_of_isTerminal p hY).1 inferInstance
  have hmap : Nonempty (f.map p).InvStruct := by
    refine ⟨(Edge.InvStruct.invStructId (p.app _ x)).ofEq ?_⟩
    apply yonedaEquiv.symm.injective
    exact hY.hom_ext _ _
  exact ⟨fun hf ↦ invStruct_of_cartesian_of_map p f hf hmap,
    fun hi ↦ ((invStruct_iff_isCartesianEdge_and_invStruct_map p f).1 hi).1⟩

end LeanFormalizations.Quasicategories
