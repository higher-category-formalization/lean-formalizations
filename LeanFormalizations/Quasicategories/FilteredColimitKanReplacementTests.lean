module

import LeanFormalizations.Quasicategories.FilteredColimitKanReplacement
import Mathlib.CategoryTheory.Functor.OfSequence

open CategoryTheory Limits SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

noncomputable section

example : anodyneExtensions (filteredColimitKanReplacementUnit.app (Δ[1] : SSet.{0})) :=
  anodyneExtensions_filteredColimitKanReplacementUnit _

example (j : Fin 3) (h : (Λ[2, j] : SSet.{0}) ⟶ filteredColimitKanReplacement.obj Δ[1]) :
    ∃ fill : Δ[2] ⟶ filteredColimitKanReplacement.obj Δ[1], h = Λ[2, j].ι ≫ fill := by
  let : (filteredColimitKanReplacement.obj (Δ[1] : SSet.{0})).KanComplex :=
    kanComplex_filteredColimitKanReplacement _
  exact KanComplex.hornFilling h

private def collapseStage : ℕ → SSet.{0}
  | 0 => Δ[1]
  | _ + 1 => Δ[0]

private def collapseStep : (n : ℕ) → collapseStage n ⟶ collapseStage (n + 1)
  | 0 => stdSimplex.σ 0
  | _ + 1 => 𝟙 _

private def collapseDiagram : ℕ ⥤ SSet.{0} := Functor.ofSequence collapseStep

-- The first transition really is nonmonic.
example : ¬ Mono (collapseDiagram.map (homOfLE (show 0 ≤ 1 by decide))) := by
  intro mono
  let : Mono (stdSimplex.{0}.σ (0 : Fin 1)) := mono
  have h : stdSimplex.{0}.δ (0 : Fin 2) = stdSimplex.δ 1 :=
    (cancel_mono (stdSimplex.σ 0)).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hVertices := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) h
  exact (by decide : (1 : Fin 2) ≠ 0) hVertices

example : IsColimit (filteredColimitKanReplacement.mapCocone (colimit.cocone collapseDiagram)) := by
  let := preservesColimitsOfShape_filteredColimitKanReplacement (J := ℕ)
  exact isColimitOfPreserves _ (colimit.isColimit collapseDiagram)

example {J : Type 1} [SmallCategory J] [IsFiltered J] {F : J ⥤ SSet.{1}}
    {c : Cocone F} (hc : IsColimit c) :
    IsColimit (filteredColimitKanReplacement.mapCocone c) := by
  let := preservesColimitsOfShape_filteredColimitKanReplacement (J := J)
  exact isColimitOfPreserves _ hc

#print axioms LeanFormalizations.CategoryTheory.terminalCellAttachmentUnitCells
#print axioms kanComplex_filteredColimitKanReplacement
#print axioms anodyneExtensions_filteredColimitKanReplacementUnit
#print axioms preservesColimitsOfShape_filteredColimitKanReplacement

end

end LeanFormalizations.Quasicategories
