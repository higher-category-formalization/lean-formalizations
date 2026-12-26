module

public import LeanFormalizations.CategoryTheory.FilteredColimitCellAttachment
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Sequential terminal-cell replacement

Iterate the terminal cell attachment along the natural numbers and take the
pointwise colimit. If the cell domains are finitely presentable, each lifting
problem into the replacement comes from a stage and acquires a filler at the
next stage. The same construction preserves filtered colimits. This is the
fixed-terminal-target case used in the proof of
[HTT Proposition 3.1.3.7(1), printed p. 158](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=176).
-/

public section

open CategoryTheory Limits Opposite HomotopicalAlgebra

universe u v

namespace LeanFormalizations.CategoryTheory

noncomputable section

variable {C : Type v} [Category.{u} C] [HasTerminal C] [HasColimitsOfSize.{u, u} C]
  {I : Type u} {A B : I → C} (f : ∀ i, A i ⟶ B i)

private def terminalCellStage : ℕ → C ⥤ C
  | 0 => 𝟭 _
  | n + 1 => terminalCellStage n ⋙ terminalCellAttachment f

private def terminalCellStep (n : ℕ) : terminalCellStage f n ⟶ terminalCellStage f (n + 1) where
  app X := (terminalCellAttachmentUnit f).app ((terminalCellStage f n).obj X)
  naturality _ _ g :=
    (terminalCellAttachmentUnit f).naturality ((terminalCellStage f n).map g)

private def terminalCellTower : ℕ ⥤ C ⥤ C :=
  Functor.ofSequence (terminalCellStep f)

private abbrev stagesAt (X : C) := (terminalCellTower f).flip.obj X

/-- The pointwise sequential colimit of the terminal-cell attachment tower. -/
def terminalCellReplacement : C ⥤ C :=
  (terminalCellTower f).flip ⋙ colim

/-- The inclusion of stage zero into the sequential replacement. -/
def terminalCellReplacementUnit : 𝟭 C ⟶ terminalCellReplacement f where
  app X := colimit.ι (stagesAt f X) 0
  naturality _ _ g := (colimit.ι_map ((terminalCellTower f).flip.map g) 0).symm

private theorem stagesAt_successor (X : C) (n : ℕ) :
    (stagesAt f X).map (homOfLE (Nat.le_add_right n 1)) =
      (terminalCellAttachmentUnit f).app ((stagesAt f X).obj n) := by
  change (((terminalCellTower f).map (homOfLE (Nat.le_add_right n 1))).app X) = _
  unfold terminalCellTower
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- The unit of sequential replacement is a relative cell complex on the given cells. -/
def terminalCellReplacementUnitCells (X : C) :
    RelativeCellComplex.{u} (fun (_ : ℕ) ↦ f) ((terminalCellReplacementUnit f).app X) where
  F := stagesAt f X
  isoBot := Iso.refl X
  incl := (colimit.cocone (stagesAt f X)).ι
  isColimit := colimit.isColimit (stagesAt f X)
  fac := Category.id_comp _
  attachCells n _ := by
    change AttachCells f ((stagesAt f X).map (homOfLE (Nat.le_add_right n 1)))
    rw [stagesAt_successor]
    exact terminalCellAttachmentUnitCells f ((stagesAt f X).obj n)

variable [∀ i, IsFinitelyPresentable.{u} (A i)]

/-- The terminal map from the replacement lifts against every generating cell. -/
theorem hasLiftingProperty_terminalCellReplacement (X : C) (i : I) :
    HasLiftingProperty (f i) (terminal.from ((terminalCellReplacement f).obj X)) := by
  refine ⟨fun {top _} _ ↦ ?_⟩
  let diagram := stagesAt f X
  let : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op (A i))) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits (coyoneda.obj (op (A i)))
  let : IsFinitelyPresentable.{0} (A i) :=
    (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := A i)).2 inferInstance
  obtain ⟨n, topAtStage, hTop⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit diagram) top
  obtain ⟨fill, hFill⟩ := exists_extension_terminalCellAttachment f (i := i) topAtStage
  change B i ⟶ diagram.obj (n + 1) at fill
  refine ⟨⟨fill ≫ colimit.ι diagram (n + 1), ?_, terminal.hom_ext _ _⟩⟩
  let top' : A i ⟶ colimit diagram := top
  change f i ≫ (fill ≫ colimit.ι diagram (n + 1)) = top'
  have hFillStage : f i ≫ fill = topAtStage ≫ diagram.map (homOfLE (Nat.le_add_right n 1)) :=
    hFill.trans (congrArg (topAtStage ≫ ·) (stagesAt_successor f X n).symm)
  rw [← Category.assoc, hFillStage, Category.assoc, colimit.w]
  exact hTop

private theorem preservesColimitsOfShape_terminalCellStage
    {J : Type u} [SmallCategory J] [IsFiltered J] (n : ℕ) :
    PreservesColimitsOfShape J (terminalCellStage f n) := by
  induction n with
  | zero => exact inferInstanceAs (PreservesColimitsOfShape J (𝟭 C))
  | succ n ih =>
      let : PreservesColimitsOfShape J (terminalCellStage f n) := ih
      let : PreservesColimitsOfShape J (terminalCellAttachment f) :=
        preservesColimitsOfShape_terminalCellAttachment (J := J) f
      exact comp_preservesColimitsOfShape _ _

/-- Sequential replacement preserves ordinary filtered colimits of all small shapes. -/
theorem preservesColimitsOfShape_terminalCellReplacement
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (terminalCellReplacement f) := by
  let : PreservesColimitsOfShape J (terminalCellTower f).flip :=
    preservesColimitsOfShape_of_evaluation _ _ (fun n ↦ by
      change PreservesColimitsOfShape J (terminalCellStage f n)
      exact preservesColimitsOfShape_terminalCellStage f n)
  exact comp_preservesColimitsOfShape _ _

end

end LeanFormalizations.CategoryTheory
