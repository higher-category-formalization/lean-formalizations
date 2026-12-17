module

import LeanFormalizations.Quasicategories.CartesianLeftFibrationColimits
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

/-! The walking arrow collapses a base edge while preserving the walking-isomorphism fiber. -/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private noncomputable def collapse := terminal.from (Δ[1] : SSet.{0})

private noncomputable def fiberMap := terminal.from SSet.coherentIso.{0}

private noncomputable def baseDiagram := ComposableArrows.mk₁ collapse

private noncomputable def totalDiagram :=
  ComposableArrows.mk₁ (pullback.fst fiberMap collapse)

private noncomputable def projection : totalDiagram ⟶ baseDiagram :=
  ComposableArrows.homMk₁ (pullback.snd fiberMap collapse) fiberMap pullback.condition

private theorem cartesian ⦃i j : Fin 2⦄ (f : i ⟶ j) :
    IsPullback (totalDiagram.map f) (projection.app i) (projection.app j) (baseDiagram.map f) := by
  fin_cases i <;> fin_cases j
  · exact IsPullback.of_id_fst
  · exact IsPullback.of_hasPullback fiberMap collapse
  · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom f)).elim
  · exact IsPullback.of_id_fst

example : ¬ Mono collapse := by
  intro h
  let a : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let b : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)
  have hab : a = b := (cancel_mono collapse).1 (terminalIsTerminal.hom_ext _ _)
  have := SSet.stdSimplex.obj₀Equiv.symm.injective
    (SSet.yonedaEquiv.symm.injective hab)
  exact (by decide : (0 : Fin 2) ≠ 1) this

example : ∃ x y : SSet.coherentIso.{0} _⦋0⦌, x ≠ y ∧ Nonempty (SSet.Edge x y) := by
  refine ⟨_, _, ?_, ⟨SSet.coherentIso.hom⟩⟩
  intro h
  exact (by decide : false ≠ true) (congrArg (fun z ↦ (z.obj 0).as.down) h)

example :
    IsPullback (pullback.fst fiberMap collapse) (pullback.snd fiberMap collapse) fiberMap collapse ∧
      leftFibrations fiberMap := by
  let last := Fin.isTerminalLast 1
  have htotal := colimitOfDiagramTerminal last totalDiagram
  have hbase := colimitOfDiagramTerminal last baseDiagram
  have hw (i : Fin 2) := projection.naturality (last.from i)
  have hf (i : Fin 2) : leftFibrations (projection.app i) := by
    have h : leftFibrations fiberMap := by
      rintro _ _ _ @⟨n, k, hk⟩
      exact SSet.coherentIso.rlp_terminal_from _ inferInstance
    fin_cases i
    · exact leftFibrations.of_isPullback (cartesian (homOfLE (by decide : (0 : Fin 2) ≤ 1))) h
    · exact h
  exact ⟨isPullback_cocone_of_cartesian projection cartesian htotal hbase fiberMap hw 0,
    leftFibrations_of_cartesian_colimit projection cartesian htotal hbase fiberMap hw hf⟩

end LeanFormalizations.Quasicategories
