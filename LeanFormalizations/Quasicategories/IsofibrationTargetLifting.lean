module

public import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration

import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative

/-!
# Isofibrations lift equivalence edges with a prescribed target

Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 3.3.18.
After lifting an inverse at one endpoint, the inner fibration changes the
representative of its inverse to recover the original edge over the base.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Equivalence edges lift with the vertex opposite face index `i`
prescribed. Index zero prescribes the target and index one the source. -/
@[expose]
def LiftsEquivalenceEdgesAt {X Y : SSet.{u}} (p : X ⟶ Y) (i : Fin 2) : Prop :=
  ∀ (a : (Δ[0] : SSet.{u}) ⟶ X) (e : (Δ[1] : SSet.{u}) ⟶ Y),
    a ≫ p = stdSimplex.δ i ≫ e →
    Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct →
    ∃ l : (Δ[1] : SSet.{u}) ⟶ X,
      stdSimplex.δ i ≫ l = a ∧ l ≫ p = e ∧
        Nonempty (Edge.mk' (yonedaEquiv l)).InvStruct

private theorem endpoint_of_edge {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : Edge x y) (i : Fin 2) :
    stdSimplex.δ i ≫ yonedaEquiv.symm e.edge =
      yonedaEquiv.symm (if i = 0 then y else x) := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  fin_cases i
  · exact congrArg yonedaEquiv.symm e.tgt_eq
  · exact congrArg yonedaEquiv.symm e.src_eq

private theorem endpoint_of_inverse {X : SSet.{u}} {x y : X _⦋0⦌}
    {e : Edge x y} (h : e.InvStruct) (i : Fin 2) :
    stdSimplex.δ i ≫ yonedaEquiv.symm h.inv.edge =
      stdSimplex.δ i.rev ≫ yonedaEquiv.symm e.edge := by
  rw [endpoint_of_edge, endpoint_of_edge]
  fin_cases i <;> rfl

private theorem homMk_inverse_eq {X : SSet.{u}} {x y : X _⦋0⦌}
    {e : Edge x y} (a b : e.InvStruct) :
    HomotopyCategory.homMk a.inv = HomotopyCategory.homMk b.inv := by
  calc
    _ = HomotopyCategory.homMk a.inv ≫
        (HomotopyCategory.homMk e ≫ HomotopyCategory.homMk b.inv) := by
      rw [HomotopyCategory.homMk_comp_homMk b.homInvId, HomotopyCategory.homMk_id,
        Category.comp_id]
    _ = _ := by
      rw [← Category.assoc, HomotopyCategory.homMk_comp_homMk a.invHomId,
        HomotopyCategory.homMk_id, Category.id_comp]

private theorem liftsEquivalenceEdgesAt_reverse {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (i : Fin 2)
    (hp : LiftsEquivalenceEdgesAt p i) : LiftsEquivalenceEdgesAt p i.rev := by
  intro a e ha he
  let : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨inv⟩ := he
  let back : (Δ[1] : SSet.{u}) ⟶ Y := yonedaEquiv.symm inv.inv.edge
  have hBack : a ≫ p = stdSimplex.δ i ≫ back := by
    rw [endpoint_of_inverse inv i, Edge.mk'_edge, Equiv.symm_apply_apply]
    exact ha
  have hInvBack : Nonempty (Edge.mk' (yonedaEquiv back)).InvStruct :=
    ⟨inv.invStructInv.ofEq (Equiv.apply_symm_apply _ _).symm⟩
  obtain ⟨l, hl, hlp, ⟨liftedInv⟩⟩ := hp a back hBack hInvBack
  let lifted := Edge.mk' (yonedaEquiv l)
  have hMap : inv.inv.edge = (lifted.map p).edge := by
    change inv.inv.edge = p.app (op ⦋1⦌) (yonedaEquiv l)
    rw [← yonedaEquiv_comp, hlp, Equiv.apply_symm_apply]
  let baseInv : (lifted.map p).InvStruct := inv.invStructInv.ofEq hMap
  have hClass :
      HomotopyCategory.homMk (liftedInv.inv.map p) = HomotopyCategory.homMk baseInv.inv :=
    homMk_inverse_eq (liftedInv.map p) baseInv
  obtain ⟨f, hf, hfClass⟩ :=
    exists_edge_representative_of_innerFibration p liftedInv.inv baseInv.inv hClass
  have hfIso : IsIso (HomotopyCategory.homMk f) := by
    rw [hfClass, ← edge_mem_equivalenceCore_iff_isIso_homMk]
    exact edge_mem_equivalenceCore_iff.mpr ⟨liftedInv.invStructInv.ofEq rfl⟩
  obtain ⟨fInv⟩ := edge_mem_equivalenceCore_iff.mp
    ((edge_mem_equivalenceCore_iff_isIso_homMk f).mpr hfIso)
  refine ⟨yonedaEquiv.symm f.edge, ?_, ?_,
    ⟨fInv.ofEq (Equiv.apply_symm_apply _ _).symm⟩⟩
  · calc
      _ = stdSimplex.δ i.rev ≫ yonedaEquiv.symm liftedInv.inv.edge := by
        rw [endpoint_of_edge, endpoint_of_edge]
      _ = stdSimplex.δ i ≫ l := by
        simpa only [Fin.rev_rev, Edge.mk'_edge, Equiv.symm_apply_apply] using
          endpoint_of_inverse liftedInv i.rev
      _ = a := hl
  · apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← Edge.map_edge, hf]
    rfl

/-- An inner fibration over a quasicategory is an isofibration exactly when
it lifts the given equivalence edge with the prescribed target vertex. -/
theorem quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdgesAtTarget
    {X Y : SSet.{u}} [Y.Quasicategory] (p : X ⟶ Y) :
    quasicategoryIsofibrations p ↔ InnerFibration p ∧ LiftsEquivalenceEdgesAt p 0 := by
  rw [quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  constructor
  · rintro ⟨hi, hl⟩
    exact ⟨hi, liftsEquivalenceEdgesAt_reverse p 1 hl⟩
  · rintro ⟨hi, hl⟩
    exact ⟨hi, liftsEquivalenceEdgesAt_reverse p 0 hl⟩

end LeanFormalizations.Quasicategories
