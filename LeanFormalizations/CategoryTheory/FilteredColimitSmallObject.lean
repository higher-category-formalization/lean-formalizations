module

public import LeanFormalizations.CategoryTheory.FilteredColimitRelativeCellAttachment
public import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits

/-!
# Filtered colimits and the small object argument

The square-indexed attachment preserves filtered colimits when both endpoints
of every generator are finitely presentable. This property passes to the
iteration used in Mathlib's functorial small object argument.
-/

public section

open CategoryTheory Limits SmallObject MorphismProperty

universe u v

namespace LeanFormalizations.CategoryTheory

set_option backward.isDefEq.respectTransparency false in
private theorem preservesColimitsOfShape_iterationStage
    {D : Type v} [Category.{u} D] [HasColimitsOfSize.{u, u} D]
    {J K : Type u} [SmallCategory J] [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K]
    {G : D ⥤ D} (η : 𝟭 D ⟶ G) [PreservesColimitsOfShape J G] (j : K) :
    PreservesColimitsOfShape J (((SuccStruct.ofNatTrans η).iterationFunctor K).obj j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    rw [show j = ⊥ from hj.eq_bot]
    let e : 𝟭 D ≅ ((SuccStruct.ofNatTrans η).iterationFunctor K).obj ⊥ :=
      ((SuccStruct.ofNatTrans η).iterationFunctorObjBotIso K).symm
    exact preservesColimitsOfShape_of_natIso e
  | succ j hj ih =>
    have := ih
    have : PreservesColimitsOfShape J
        (((SuccStruct.ofNatTrans η).iterationFunctor K).obj j ⋙ G) :=
      comp_preservesColimitsOfShape _ _
    let e : (((SuccStruct.ofNatTrans η).iterationFunctor K).obj j ⋙ G) ≅
        ((SuccStruct.ofNatTrans η).iterationFunctor K).obj (Order.succ j) :=
      ((SuccStruct.ofNatTrans η).iterationFunctorObjSuccIso j hj).symm
    exact preservesColimitsOfShape_of_natIso e
  | isSuccLimit j hj ih =>
    exact (ObjectProperty.preservesColimitsOfShape J).prop_of_isColimit
      (((SuccStruct.ofNatTrans η).iterationFunctor K).isColimitOfIsWellOrderContinuous j hj)
      (fun k ↦ ih k.1 k.2)

/-- Mathlib's small object iteration for finitely presentable cells preserves
filtered colimits of arrows. The input codomain may vary. -/
theorem preservesColimitsOfShape_smallObjectIteration
    {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
    (I : MorphismProperty C) (κ : Cardinal.{u}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    [I.IsCardinalForSmallObjectArgument κ]
    (hA : ∀ i : I.toSet, IsFinitelyPresentable.{u} (i : Arrow C).left)
    (hB : ∀ i : I.toSet, IsFinitelyPresentable.{u} (i : Arrow C).right)
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (SmallObject.iteration I κ) := by
  have := SmallObject.hasColimitsOfShape_discrete I κ
  have := SmallObject.hasPushouts I κ
  have := SmallObject.hasIterationOfShape I κ
  let := hA
  let := hB
  have : PreservesColimitsOfShape J (SmallObject.functor I.homFamily) :=
    preservesColimitsOfShape_relativeCellAttachment (J := J) I.homFamily
  apply (ObjectProperty.preservesColimitsOfShape J).prop_of_isColimit
    ((SmallObject.succStruct I κ).isColimitIterationCocone κ.ord.ToType)
  exact fun j ↦ preservesColimitsOfShape_iterationStage (SmallObject.ε I.homFamily) j

end LeanFormalizations.CategoryTheory
