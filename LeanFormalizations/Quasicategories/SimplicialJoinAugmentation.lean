module

public import LeanFormalizations.Quasicategories.SimplicialJoin

/-!
# The augmentation of an ordinary simplicial join

At the empty ordinal, the indexing category for the pointwise join has the
pair of empty ordinals as a terminal object. Evaluation of the augmented
join there therefore gives the product of the values at the empty ordinal.
For terminally augmented inputs that product is terminal. This compares the
augmented join with the terminal augmentation of its ordinary restriction
in the ordered-sum construction of HTT Definition 1.2.8.1.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

local notation "emptyOrdinal" => (op WithInitial.star : AugmentedSimplexCategoryᵒᵖ)

private def emptyJoinObject : CostructuredArrow augmentedOrdinalSum emptyOrdinal :=
  CostructuredArrow.mk (Y := (emptyOrdinal, emptyOrdinal)) (𝟙 emptyOrdinal)

private def emptyJoinObjectIsTerminal : IsTerminal emptyJoinObject := by
  refine IsTerminal.ofUniqueHom (fun j ↦ ?_) (fun j f ↦ ?_)
  · refine CostructuredArrow.homMk
      ((WithInitial.starInitial.to j.left.1.unop).op ×ₘ
        (WithInitial.starInitial.to j.left.2.unop).op) ?_
    apply Quiver.Hom.unop_inj
    exact WithInitial.starInitial.hom_ext _ _
  · apply CostructuredArrow.hom_ext
    apply Prod.hom_ext
    all_goals
      apply Quiver.Hom.unop_inj
      exact WithInitial.starInitial.hom_ext _ _

/-- The value of the augmented join at the empty ordinal is the product of
the values of its factors at the empty ordinal. -/
def augmentedJoinEmptyValueIso (X Y : AugmentedSSet.{u}) :
    (augmentedJoinBifunctor.obj (X, Y)).obj emptyOrdinal ≅
      (X.obj emptyOrdinal × Y.obj emptyOrdinal : Type u) :=
  (augmentedJoinIsPointwiseLeftKanExtension X Y emptyOrdinal).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal emptyJoinObjectIsTerminal _)

private def augmentedJoinTerminalAtEmpty (X Y : SSet.{u}) :
    IsTerminal
      ((augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y)).obj
        emptyOrdinal) := by
  have terminalProduct : IsTerminal (PUnit.{u + 1} × PUnit.{u + 1} : Type u) := by
    refine IsTerminal.ofUniqueHom (fun _ ↦ ↾fun _ ↦ (PUnit.unit, PUnit.unit)) (fun _ f ↦ ?_)
    apply ConcreteCategory.hom_ext
    intro x
    exact Subsingleton.elim _ _
  exact terminalProduct.ofIso
    (augmentedJoinEmptyValueIso (terminalAugmentation.obj X) (terminalAugmentation.obj Y)).symm

/-- The terminal augmentation of an ordinary simplicial join agrees with the
augmented join of the two terminally augmented inputs. -/
def terminalAugmentationJoinIso (X Y : SSet.{u}) :
    terminalAugmentation.obj (simplicialJoin X Y) ≅
      augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y) := by
  let join := augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y)
  let terminalAtEmpty := augmentedJoinTerminalAtEmpty X Y
  refine NatIso.ofComponents (fun ⟨d⟩ ↦ ?_) ?_
  · cases d with
    | star => exact Types.isTerminalPUnit.uniqueUpToIso terminalAtEmpty
    | of d => exact Iso.refl _
  · rintro ⟨d⟩ ⟨e⟩ f
    cases e with
    | star => exact terminalAtEmpty.hom_ext _ _
    | of e =>
      cases d with
      | star => exact (WithInitial.false_of_to_star f.unop).elim
      | of d =>
        change join.map f ≫ 𝟙 _ = 𝟙 _ ≫ join.map f
        simp

/-- At every ordinary simplex, the augmentation comparison has identity
component. -/
theorem terminalAugmentationJoinIso_hom_app_of (X Y : SSet.{u}) (d : SimplexCategory) :
    (terminalAugmentationJoinIso X Y).hom.app (op (WithInitial.of d)) =
      𝟙 ((simplicialJoin X Y).obj (op d)) := by
  unfold terminalAugmentationJoinIso
  rfl

/-- The augmentation comparison is natural in both ordinary simplicial
sets. -/
theorem terminalAugmentationJoinIso_naturality {X X' Y Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    terminalAugmentation.map (simplicialJoinBifunctor.map (f ×ₘ g)) ≫
        (terminalAugmentationJoinIso X' Y').hom =
      (terminalAugmentationJoinIso X Y).hom ≫
        augmentedJoinBifunctor.map (terminalAugmentation.map f ×ₘ terminalAugmentation.map g) := by
  apply NatTrans.ext
  funext d
  obtain ⟨d⟩ := d
  cases d with
  | star => exact (augmentedJoinTerminalAtEmpty X' Y').hom_ext _ _
  | of d =>
    simp only [NatTrans.comp_app, terminalAugmentationJoinIso_hom_app_of]
    rfl

end

end LeanFormalizations.Quasicategories
