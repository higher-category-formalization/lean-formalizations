module

public import LeanFormalizations.Quasicategories.SimplicialJoin
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Pushouts of simplicial joins

In the simplicial join of HTT Definition 1.2.8.1, each variable separately preserves
pushouts. The augmentation is computed by evaluation in nonempty degrees and by the
singleton functor in the empty degree. A singleton diagram on the connected pushout
shape has singleton colimit. The other steps are pointwise products with a fixed type,
left Kan extension, and restriction.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

private theorem terminalAugmentation_preservesPushouts :
    PreservesColimitsOfShape WalkingSpan terminalAugmentation.{u} := by
  apply preservesColimitsOfShape_of_evaluation
  rintro ⟨d⟩
  cases d with
  | of d =>
    change PreservesColimitsOfShape WalkingSpan ((evaluation _ (Type u)).obj (op d))
    infer_instance
  | star =>
    change PreservesColimitsOfShape WalkingSpan ((Functor.const SSet.{u}).obj (PUnit : Type u))
    refine ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨?_⟩⟩⟩
    change IsColimit (constCocone WalkingSpan (PUnit : Type u))
    exact isColimitConstCocone _ _

private noncomputable abbrev finishAugmentedJoin :
    (AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ ⥤ Type u) ⥤ SSet.{u} :=
  augmentedOrdinalSum.lan ⋙ (Functor.whiskeringLeft _ _ _).obj AugmentedSimplexCategory.inclusion.op

private theorem finishAugmentedJoin_preservesPushouts :
    PreservesColimitsOfShape WalkingSpan finishAugmentedJoin.{u} := by
  let preservesKanExtension : PreservesColimitsOfShape WalkingSpan (augmentedOrdinalSum.lan (H := Type u)) :=
    (augmentedOrdinalSum.lanAdjunction (Type u)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  dsimp only [finishAugmentedJoin]
  infer_instance

/-- The simplicial join with a fixed left factor preserves pushouts. -/
theorem simplicialJoinLeft_preservesPushouts (K : SSet.{u}) :
    PreservesColimitsOfShape WalkingSpan (simplicialJoinUnderLeft K ⋙ Under.forget K) := by
  let fixed := terminalAugmentation.obj K
  let extProd := ((Functor.const AugmentedSSet.{u}).obj fixed).prod' (𝟭 _) ⋙
    externalProductBifunctor _ _ (Type u)
  let preservesExternalProduct : PreservesColimitsOfShape WalkingSpan extProd := by
    apply preservesColimitsOfShape_of_evaluation
    rintro ⟨i, j⟩
    change PreservesColimitsOfShape WalkingSpan
      ((evaluation _ _).obj j ⋙ tensorLeft (fixed.obj i))
    infer_instance
  let preservesAugmentation := terminalAugmentation_preservesPushouts.{u}
  let preservesFinishing := finishAugmentedJoin_preservesPushouts.{u}
  let G := terminalAugmentation ⋙ extProd ⋙ finishAugmentedJoin
  let preservesJoin : PreservesColimitsOfShape WalkingSpan G := by
    dsimp only [G]
    infer_instance
  apply preservesColimitsOfShape_of_natIso (F := G)
  refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
  intro X Y f
  simp only [Iso.refl_hom]
  change finishAugmentedJoin.map ((externalProductBifunctor _ _ (Type u)).map
      (𝟙 fixed ×ₘ terminalAugmentation.map f)) =
    finishAugmentedJoin.map ((externalProductBifunctor _ _ (Type u)).map
      (terminalAugmentation.map (𝟙 K) ×ₘ terminalAugmentation.map f))
  rw [terminalAugmentation.map_id K]

/-- The simplicial join with a fixed right factor preserves pushouts. -/
theorem simplicialJoinRight_preservesPushouts (K : SSet.{u}) :
    PreservesColimitsOfShape WalkingSpan (simplicialJoinUnderRight K ⋙ Under.forget K) := by
  let fixed := terminalAugmentation.obj K
  let extProd := (𝟭 AugmentedSSet.{u}).prod' ((Functor.const _).obj fixed) ⋙
    externalProductBifunctor _ _ (Type u)
  let preservesExternalProduct : PreservesColimitsOfShape WalkingSpan extProd := by
    apply preservesColimitsOfShape_of_evaluation
    rintro ⟨i, j⟩
    change PreservesColimitsOfShape WalkingSpan
      ((evaluation _ _).obj i ⋙ tensorRight (fixed.obj j))
    let preservesTensor : PreservesColimitsOfShape WalkingSpan (tensorRight (fixed.obj j)) :=
      preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (fixed.obj j))
    infer_instance
  let preservesAugmentation := terminalAugmentation_preservesPushouts.{u}
  let preservesFinishing := finishAugmentedJoin_preservesPushouts.{u}
  let G := terminalAugmentation ⋙ extProd ⋙ finishAugmentedJoin
  let preservesJoin : PreservesColimitsOfShape WalkingSpan G := by
    dsimp only [G]
    infer_instance
  apply preservesColimitsOfShape_of_natIso (F := G)
  refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
  intro X Y f
  simp only [Iso.refl_hom]
  change finishAugmentedJoin.map ((externalProductBifunctor _ _ (Type u)).map
      (terminalAugmentation.map f ×ₘ 𝟙 fixed)) =
    finishAugmentedJoin.map ((externalProductBifunctor _ _ (Type u)).map
      (terminalAugmentation.map f ×ₘ terminalAugmentation.map (𝟙 K)))
  rw [terminalAugmentation.map_id K]

end LeanFormalizations.Quasicategories
