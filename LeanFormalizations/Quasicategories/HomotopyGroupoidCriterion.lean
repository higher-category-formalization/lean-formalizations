module

public import LeanFormalizations.Quasicategories.EquivalenceCoreKan
public import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses

/-!
# Kan complexes and groupoid homotopy categories

HTT Proposition 1.2.5.1 compares the Kan condition with the two one-sided
horn conditions and with having a groupoid homotopy category.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

private theorem terminal_oneSidedFibrations_of_kanComplex {X : SSet.{u}} (h : X.KanComplex) :
    leftFibrations (terminal.from X) ∧ rightFibrations (terminal.from X) := by
  have hp := (fibration_iff (terminal.from X)).mp h
  rw [kanFibrations_eq_left_inf_right] at hp
  exact hp

private theorem edge_invStruct_of_terminal_rightFibration {X : SSet.{u}} [X.Quasicategory]
    (hp : rightFibrations (terminal.from X)) {x y : X _⦋0⦌} (e : Edge x y) :
    Nonempty e.InvStruct := by
  let p := terminal.from X
  let z : (⊤_ SSet.{u}) _⦋0⦌ := p.app (op ⦋0⦌) x
  have hz : (Edge.id z).edge = (e.map p).edge :=
    (SSet.yonedaEquiv (X := ⊤_ SSet.{u}) (n := ⦋1⦌)).symm.injective
      (terminalIsTerminal.hom_ext _ _)
  exact rightFibrations_reflect_edgeInvStruct hp e ⟨(Edge.InvStruct.invStructId z).ofEq hz⟩

/-- Filling the right horns characterizes Kan complexes (HTT Proposition 1.2.5.1). -/
theorem rightFibrations_terminal_iff_kanComplex (X : SSet.{u}) :
    rightFibrations (terminal.from X) ↔ X.KanComplex := by
  constructor
  · intro h
    have : X.Quasicategory :=
      (SSet.quasicategory_iff_of_isTerminal (terminal.from X) terminalIsTerminal).mpr
        ⟨rightFibrations_le_innerFibrations _ h⟩
    exact kanComplex_of_quasicategory_of_invStruct
      (fun s ↦ edge_invStruct_of_terminal_rightFibration h (Edge.mk' s))
  · exact fun h ↦ (terminal_oneSidedFibrations_of_kanComplex h).2

/-- Filling the left horns characterizes Kan complexes (HTT Proposition 1.2.5.1). -/
theorem leftFibrations_terminal_iff_kanComplex (X : SSet.{u}) :
    leftFibrations (terminal.from X) ↔ X.KanComplex := by
  constructor
  · intro h
    let e := (terminalIsTerminal.isTerminalObj SSet.opEquivalence.{u}.functor).uniqueUpToIso
      terminalIsTerminal
    have hR : rightFibrations (terminal.from X.op) := by
      have hp := (leftFibrations_iff_op_rightFibrations (terminal.from X)).mp h
      have he : SSet.opFunctor.map (terminal.from X) ≫ e.hom = terminal.from X.op :=
        terminalIsTerminal.hom_ext _ _
      rw [← he]
      exact (rightFibrations.cancel_right_of_respectsIso _ e.hom).mpr hp
    have : X.op.KanComplex := (rightFibrations_terminal_iff_kanComplex X.op).mp hR
    have : X.op.op.KanComplex := inferInstance
    let doubleOp : X.op.op ≅ X := SSet.opFunctorCompOpFunctorIso.app X
    have : Fibration doubleOp.inv :=
      (fibration_iff _).mpr ((fibrations SSet.{u}).of_isIso _)
    exact isFibrant_of_fibration doubleOp.inv
  · exact fun h ↦ (terminal_oneSidedFibrations_of_kanComplex h).1

/-- The comparison from the homotopy category to the category of edge homotopy classes. -/
@[expose]
noncomputable def toEdgeHomotopyCategory (X : SSet.{u}) [X.Quasicategory] :
    X.HomotopyCategory ⥤ ((truncation 2).obj X).HomotopyCategory₂ :=
  Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
    (fun e ↦ Truncated.HomotopyCategory₂.homMk e)
    (fun x ↦ Truncated.HomotopyCategory₂.homMk_id (.mk x))
    (fun t ↦ t.homotopyCategory₂_fac)

/-- A simplicial set is Kan exactly when it is a quasicategory whose actual
homotopy category is a groupoid (HTT Proposition 1.2.5.1). -/
theorem kanComplex_iff_quasicategory_and_isGroupoid (X : SSet.{u}) :
    X.KanComplex ↔ X.Quasicategory ∧ IsGroupoid X.HomotopyCategory := by
  constructor
  · intro h
    have : X.Quasicategory := inferInstance
    have hp := (terminal_oneSidedFibrations_of_kanComplex h).2
    refine ⟨inferInstance, ⟨?_⟩⟩
    intro x y f
    induction f using SSet.HomotopyCategory.hom_rec with
    | homMk e =>
      obtain ⟨a⟩ := edge_invStruct_of_terminal_rightFibration hp e
      exact ⟨⟨HomotopyCategory.homMk a.inv,
        (HomotopyCategory.homMk_comp_homMk a.homInvId).trans (HomotopyCategory.homMk_id _),
        (HomotopyCategory.homMk_comp_homMk a.invHomId).trans (HomotopyCategory.homMk_id _)⟩⟩
    | comp f g hf hg => infer_instance
  · rintro ⟨hX, hGroupoid⟩
    apply kanComplex_of_quasicategory_of_invStruct
    intro s
    let e := Edge.mk' s
    let F := toEdgeHomotopyCategory X
    have : IsIso (HomotopyCategory.homMk e) := hGroupoid.all_isIso _
    have hmap : IsIso (F.map (HomotopyCategory.homMk e)) := inferInstance
    have he : F.map (HomotopyCategory.homMk e) =
        Truncated.HomotopyCategory₂.homMk e.toTruncated := by
      dsimp only [F, toEdgeHomotopyCategory, HomotopyCategory.homMk]
      exact Truncated.HomotopyCategory.lift_map_homMk _ _
        (fun x ↦ Truncated.HomotopyCategory₂.homMk_id (.mk x))
        (fun t ↦ t.homotopyCategory₂_fac) e.toTruncated
    rw [he] at hmap
    exact (SSet.edge_invStruct_iff_isIso₂ e).mpr hmap

end LeanFormalizations.Quasicategories
