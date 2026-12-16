module

public import LeanFormalizations.CategoryTheory.FilteredColimitCellAttachment
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Kan replacement preserving filtered colimits

Iterate terminal horn attachment along the natural numbers and take the
pointwise colimit. Finite presentability of the horns gives fillers in the
colimit. The construction supplies a simplicial route to the finite-subcomplex
factorization argument in HTT Lemma 5.3.1.20.
[HTT, April 9, 2017, printed p. 388](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=406).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HomotopicalAlgebra LeanFormalizations.CategoryTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev HornIndex := ULift.{u} (Σ n : ℕ, Fin (n + 2))

private abbrev hornCell (i : HornIndex.{u}) :
    (Λ[i.down.1 + 1, i.down.2] : SSet.{u}) ⟶ Δ[i.down.1 + 1] :=
  Λ[i.down.1 + 1, i.down.2].ι

private def replacementStage : ℕ → SSet.{u} ⥤ SSet.{u}
  | 0 => 𝟭 _
  | n + 1 => replacementStage n ⋙ terminalCellAttachment hornCell.{u}

private def replacementStep (n : ℕ) : replacementStage.{u} n ⟶ replacementStage (n + 1) where
  app X := (terminalCellAttachmentUnit hornCell.{u}).app ((replacementStage n).obj X)
  naturality _ _ f :=
    (terminalCellAttachmentUnit hornCell.{u}).naturality ((replacementStage n).map f)

private def replacementTower : ℕ ⥤ SSet.{u} ⥤ SSet.{u} :=
  Functor.ofSequence replacementStep.{u}

private abbrev stagesAt (X : SSet.{u}) := replacementTower.flip.obj X

/-- The pointwise sequential colimit of the terminal horn-attachment tower. -/
def filteredColimitKanReplacement : SSet.{u} ⥤ SSet.{u} :=
  replacementTower.flip ⋙ colim

/-- The inclusion of stage zero into the sequential Kan replacement. -/
def filteredColimitKanReplacementUnit : 𝟭 SSet.{u} ⟶ filteredColimitKanReplacement where
  app X := colimit.ι (stagesAt X) 0
  naturality _ _ f := (colimit.ι_map (replacementTower.flip.map f) 0).symm

private theorem stagesAt_successor (X : SSet.{u}) (n : ℕ) :
    (stagesAt X).map (homOfLE (Nat.le_add_right n 1)) =
      (terminalCellAttachmentUnit hornCell.{u}).app ((stagesAt X).obj n) := by
  change ((replacementTower.map (homOfLE (Nat.le_add_right n 1))).app X) = _
  unfold replacementTower
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- The sequential replacement sends every simplicial set to a Kan complex. -/
theorem kanComplex_filteredColimitKanReplacement (X : SSet.{u}) :
    (filteredColimitKanReplacement.obj X).KanComplex := by
  let diagram := stagesAt X
  have hStep (k : ℕ) : diagram.map (homOfLE (Nat.le_add_right k 1)) =
      (terminalCellAttachmentUnit hornCell.{u}).app (diagram.obj k) :=
    stagesAt_successor X k
  change (colimit diagram).KanComplex
  apply (isFibrant_iff _).2
  constructor
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro A B f h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  refine ⟨fun {top _} _ ↦ ?_⟩
  let H : SSet.{u} := Λ[n + 1, i]
  let : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op H)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits (coyoneda.obj (op H))
  let : IsFinitelyPresentable.{0} H :=
    (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := H)).2 inferInstance
  obtain ⟨k, topAtStage, hTop⟩ :=
    IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit diagram) top
  obtain ⟨fill, hFill⟩ := exists_extension_terminalCellAttachment hornCell.{u}
    (i := ⟨⟨n, i⟩⟩) topAtStage
  change Δ[n + 1] ⟶ diagram.obj (k + 1) at fill
  refine ⟨⟨fill ≫ colimit.ι diagram (k + 1), ?_, terminal.hom_ext _ _⟩⟩
  have hFillStage : Λ[n + 1, i].ι ≫ fill =
      topAtStage ≫ diagram.map (homOfLE (Nat.le_add_right k 1)) :=
    hFill.trans (congrArg (topAtStage ≫ ·) (hStep k).symm)
  rw [← Category.assoc, hFillStage, Category.assoc, colimit.w]
  exact hTop

private theorem preservesColimitsOfShape_replacementStage
    {J : Type u} [SmallCategory J] [IsFiltered J] (n : ℕ) :
    PreservesColimitsOfShape J (replacementStage.{u} n) := by
  induction n with
  | zero => exact inferInstanceAs (PreservesColimitsOfShape J (𝟭 SSet.{u}))
  | succ n ih =>
      let : PreservesColimitsOfShape J (replacementStage.{u} n) := ih
      let : PreservesColimitsOfShape J (terminalCellAttachment hornCell.{u}) :=
        preservesColimitsOfShape_terminalCellAttachment (J := J) hornCell.{u}
      exact comp_preservesColimitsOfShape _ _

private def replacementUnitCells (X : SSet.{u}) :
    RelativeCellComplex.{u} (fun (_ : ℕ) ↦ hornCell.{u})
      (filteredColimitKanReplacementUnit.app X) where
  F := stagesAt X
  isoBot := Iso.refl X
  incl := (colimit.cocone (stagesAt X)).ι
  isColimit := colimit.isColimit (stagesAt X)
  fac := Category.id_comp _
  attachCells n _ := by
    change AttachCells hornCell.{u} ((stagesAt X).map (homOfLE (Nat.le_add_right n 1)))
    rw [stagesAt_successor]
    exact terminalCellAttachmentUnitCells hornCell.{u} ((stagesAt X).obj n)

/-- The stage-zero inclusion is anodyne for the actual sequential replacement. -/
theorem anodyneExtensions_filteredColimitKanReplacementUnit (X : SSet.{u}) :
    anodyneExtensions (filteredColimitKanReplacementUnit.app X) := by
  rw [SSet.anodyneExtensions_eq_llp_rlp]
  apply SSet.modelCategoryQuillen.J.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp ℕ
  exact ⟨(replacementUnitCells X).transfiniteCompositionOfShape' (fun cell ↦
    SSet.modelCategoryQuillen.horn_ι_mem_J (cell.i.down.1 + 1) cell.i.down.2)⟩

/-- The functor preserves ordinary filtered colimits of all small shapes. -/
theorem preservesColimitsOfShape_filteredColimitKanReplacement
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J filteredColimitKanReplacement.{u} := by
  let : PreservesColimitsOfShape J replacementTower.{u}.flip :=
    preservesColimitsOfShape_of_evaluation _ _ (fun n ↦ by
      change PreservesColimitsOfShape J (replacementStage n)
      exact preservesColimitsOfShape_replacementStage n)
  exact comp_preservesColimitsOfShape _ _

end

end LeanFormalizations.Quasicategories
