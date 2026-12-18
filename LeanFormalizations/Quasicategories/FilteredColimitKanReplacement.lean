module

public import LeanFormalizations.CategoryTheory.FilteredColimitTerminalCellReplacement
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Kan replacement preserving filtered colimits

Iterate terminal horn attachment along the natural numbers and take the
pointwise colimit. Finite presentability of the horns gives fillers in the
colimit. The construction supplies a simplicial route to the finite-subcomplex
factorization argument in HTT Lemma 5.3.1.20.
[HTT, April 9, 2017, printed p. 388](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=406).
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open HomotopicalAlgebra LeanFormalizations.CategoryTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev HornIndex := ULift.{u} (Σ n : ℕ, Fin (n + 2))

private abbrev hornCell (i : HornIndex.{u}) :
    (Λ[i.down.1 + 1, i.down.2] : SSet.{u}) ⟶ Δ[i.down.1 + 1] :=
  Λ[i.down.1 + 1, i.down.2].ι

/-- The pointwise sequential colimit of the terminal horn-attachment tower. -/
def filteredColimitKanReplacement : SSet.{u} ⥤ SSet.{u} :=
  terminalCellReplacement hornCell.{u}

/-- The inclusion of stage zero into the sequential Kan replacement. -/
def filteredColimitKanReplacementUnit : 𝟭 SSet.{u} ⟶ filteredColimitKanReplacement :=
  terminalCellReplacementUnit hornCell.{u}

/-- The sequential replacement sends every simplicial set to a Kan complex. -/
theorem kanComplex_filteredColimitKanReplacement (X : SSet.{u}) :
    (filteredColimitKanReplacement.obj X).KanComplex := by
  have lift (i : HornIndex.{u}) := hasLiftingProperty_terminalCellReplacement hornCell.{u} X i
  change ((terminalCellReplacement hornCell.{u}).obj X).KanComplex
  apply (isFibrant_iff _).2
  constructor
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  exact lift ⟨⟨n, i⟩⟩

/-- The stage-zero inclusion is anodyne for the actual sequential replacement. -/
theorem anodyneExtensions_filteredColimitKanReplacementUnit (X : SSet.{u}) :
    anodyneExtensions (filteredColimitKanReplacementUnit.app X) := by
  rw [SSet.anodyneExtensions_eq_llp_rlp]
  apply SSet.modelCategoryQuillen.J.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp ℕ
  exact ⟨(terminalCellReplacementUnitCells hornCell.{u} X).transfiniteCompositionOfShape'
    (fun cell ↦ SSet.modelCategoryQuillen.horn_ι_mem_J (cell.i.down.1 + 1) cell.i.down.2)⟩

/-- The functor preserves ordinary filtered colimits of all small shapes. -/
theorem preservesColimitsOfShape_filteredColimitKanReplacement
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J filteredColimitKanReplacement.{u} :=
  preservesColimitsOfShape_terminalCellReplacement hornCell.{u}

end

end LeanFormalizations.Quasicategories
