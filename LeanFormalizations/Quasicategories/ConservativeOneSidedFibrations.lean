module

public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.RightAnodyneInterval
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses

/-!
# Conservative maps and one-sided fibrations

Cisinski, *Higher Categories and Homotopical Algebra*, Definition 3.4.6,
Remark 3.4.7, and Proposition 3.4.8.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- An edge admits an inverse triangle at each vertex. The two witnesses
can be chosen independently. -/
@[expose]
def EdgeHasInverses {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
  (∃ f : Edge y x, Nonempty (Edge.CompStruct e f (Edge.id x))) ∧
    (∃ g : Edge y x, Nonempty (Edge.CompStruct g e (Edge.id y)))

/-- A conservative simplicial map reflects the existence of inverse triangles
for each actual edge. -/
@[expose]
def Conservative {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), EdgeHasInverses (e.map p) → EdgeHasInverses e

private theorem edgeHasInverses_of_invStruct {X : SSet.{u}} {x y : X _⦋0⦌}
    {e : Edge x y} (h : e.InvStruct) : EdgeHasInverses e :=
  ⟨⟨h.inv, ⟨h.homInvId⟩⟩, ⟨h.inv, ⟨h.invHomId⟩⟩⟩

/-- A quasicategory edge has both inverse triangles precisely when its
fundamental-category arrow is invertible. -/
theorem edgeHasInverses_iff_isIso_homMk {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : Edge x y) :
    EdgeHasInverses e ↔ IsIso (HomotopyCategory.homMk e) := by
  constructor
  · rintro ⟨⟨f, ⟨hf⟩⟩, ⟨g, ⟨hg⟩⟩⟩
    have hLeft := (HomotopyCategory.homMk_comp_homMk hf).trans
      (HomotopyCategory.homMk_id _)
    have hRight := (HomotopyCategory.homMk_comp_homMk hg).trans
      (HomotopyCategory.homMk_id _)
    have heq : HomotopyCategory.homMk f = HomotopyCategory.homMk g := calc
      _ = (HomotopyCategory.homMk g ≫ HomotopyCategory.homMk e) ≫
          HomotopyCategory.homMk f := by rw [hRight, Category.id_comp]
      _ = _ := by rw [Category.assoc, hLeft, Category.comp_id]
    exact ⟨⟨HomotopyCategory.homMk f, hLeft, heq.symm ▸ hRight⟩⟩
  · intro h
    obtain ⟨i⟩ := edge_mem_equivalenceCore_iff.mp
      ((edge_mem_equivalenceCore_iff_isIso_homMk e).mpr h)
    exact edgeHasInverses_of_invStruct (i.ofEq rfl)

private theorem nonempty_invStruct_of_edgeHasInverses {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} {e : Edge x y} (h : EdgeHasInverses e) : Nonempty e.InvStruct := by
  obtain ⟨i⟩ := edge_mem_equivalenceCore_iff.mp
    ((edge_mem_equivalenceCore_iff_isIso_homMk e).mpr
      ((edgeHasInverses_iff_isIso_homMk e).mp h))
  exact ⟨i.ofEq rfl⟩

/-- On quasicategories, conservativity on edges is reflection of
isomorphisms by the induced fundamental-category functor. -/
theorem conservative_iff_reflectsIsomorphisms {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) :
    Conservative p ↔ (mapHomotopyCategory p).ReflectsIsomorphisms := by
  constructor
  · intro hp
    constructor
    intro x y f hf
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    exact (edgeHasInverses_iff_isIso_homMk e).mp
      (hp e ((edgeHasInverses_iff_isIso_homMk (e.map p)).mpr hf))
  · intro hp x y e he
    let : IsIso ((mapHomotopyCategory p).map (HomotopyCategory.homMk e)) :=
      (edgeHasInverses_iff_isIso_homMk (e.map p)).mp he
    exact (edgeHasInverses_iff_isIso_homMk e).mpr (hp.reflects (HomotopyCategory.homMk e))

/-- A right fibration with quasicategory base is a conservative isofibration. -/
theorem conservative_isofibration_of_rightFibrations {X Y : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Y} (hp : rightFibrations p) :
    Conservative p ∧ quasicategoryIsofibrations p := by
  let hi : InnerFibration p := (innerFibration_iff p).mpr (rightFibrations_le_innerFibrations p hp)
  let : X.Quasicategory := quasicategory_of_innerFibration p
  have hSource : rightAnodyneExtensions coherentIso.sourceInclusion.{u} := by
    rw [coherentIso.sourceInclusion_eq_const]
    exact RightAnodyneInterval.vertex_right false
  refine ⟨?_, (quasicategoryIsofibrations_iff p).mpr ⟨hi, hSource _ hp⟩⟩
  intro x y e h
  obtain ⟨i⟩ := rightFibrations_reflect_edgeInvStruct hp e (nonempty_invStruct_of_edgeHasInverses h)
  exact edgeHasInverses_of_invStruct i

/-- A left fibration with quasicategory base is a conservative isofibration. -/
theorem conservative_isofibration_of_leftFibrations {X Y : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Y} (hp : leftFibrations p) :
    Conservative p ∧ quasicategoryIsofibrations p := by
  let hi : InnerFibration p := (innerFibration_iff p).mpr (leftFibrations_le_innerFibrations p hp)
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let : X.op.Quasicategory := quasicategory_op
  refine ⟨?_, (quasicategoryIsofibrations_iff p).mpr
    ⟨hi, leftAnodyneExtensions_coherentSource p hp⟩⟩
  intro x y e h
  have hRight := (leftFibrations_iff_op_rightFibrations p).mp hp
  let eOp := Edge.mk' (opObjEquiv.symm e.edge : X.op _⦋1⦌)
  obtain ⟨i⟩ := nonempty_invStruct_of_edgeHasInverses h
  obtain ⟨iOp⟩ := nonempty_invStruct_op (e.map p).edge ⟨i.ofEq rfl⟩
  obtain ⟨jOp⟩ := rightFibrations_reflect_edgeInvStruct hRight eOp ⟨iOp.ofEq rfl⟩
  obtain ⟨jOpOp⟩ := nonempty_invStruct_op eOp.edge ⟨jOp.ofEq rfl⟩
  exact edgeHasInverses_of_invStruct
    ((jOpOp.map (opFunctorCompOpFunctorIso.hom.app X)).ofEq (hom' := e) rfl)

end LeanFormalizations.Quasicategories
