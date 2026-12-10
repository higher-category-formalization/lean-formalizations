module

public import LeanFormalizations.Quasicategories.SimplicialJoin
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Connected colimits of simplicial joins

In the simplicial join of HTT Definition 1.2.8.1, each variable separately preserves
connected colimits, including pushouts and coequalizers. The augmentation is computed
by evaluation in nonempty degrees and by the singleton functor in the empty degree.
The singleton diagram on a connected shape has singleton colimit. The other steps are
pointwise products with a fixed type, left Kan extension, and restriction.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories

section Connected

variable (J : Type v) [Category.{w} J] [IsConnected J] [Small.{u} J]

private theorem terminalAugmentation_preservesConnectedColimits :
    PreservesColimitsOfShape J terminalAugmentation.{u} := by
  apply preservesColimitsOfShape_of_evaluation
  rintro ⟨d⟩
  cases d with
  | of d =>
    change PreservesColimitsOfShape J ((evaluation _ (Type u)).obj (op d))
    infer_instance
  | star =>
    change PreservesColimitsOfShape J ((Functor.const SSet.{u}).obj (PUnit : Type u))
    refine ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨?_⟩⟩⟩
    change IsColimit (constCocone J (PUnit : Type u))
    exact isColimitConstCocone _ _

private noncomputable abbrev finishAugmentedJoin :
    (AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ ⥤ Type u) ⥤ SSet.{u} :=
  augmentedOrdinalSum.lan ⋙ (Functor.whiskeringLeft _ _ _).obj AugmentedSimplexCategory.inclusion.op

omit [IsConnected J] in
private theorem finishAugmentedJoin_preservesColimits :
    PreservesColimitsOfShape J finishAugmentedJoin.{u} := by
  let preservesKanExtension : PreservesColimitsOfShape J (augmentedOrdinalSum.lan (H := Type u)) :=
    (augmentedOrdinalSum.lanAdjunction (Type u)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  dsimp only [finishAugmentedJoin]
  infer_instance

/-- The simplicial join with a fixed left factor preserves connected colimits. -/
theorem simplicialJoinLeft_preservesConnectedColimits (K : SSet.{u}) :
    PreservesColimitsOfShape J (simplicialJoinUnderLeft K ⋙ Under.forget K) := by
  let fixed := terminalAugmentation.obj K
  let extProd := ((Functor.const AugmentedSSet.{u}).obj fixed).prod' (𝟭 _) ⋙
    externalProductBifunctor _ _ (Type u)
  let preservesExternalProduct : PreservesColimitsOfShape J extProd := by
    apply preservesColimitsOfShape_of_evaluation
    rintro ⟨i, j⟩
    change PreservesColimitsOfShape J
      ((evaluation _ _).obj j ⋙ tensorLeft (fixed.obj i))
    infer_instance
  let preservesAugmentation := terminalAugmentation_preservesConnectedColimits.{u} J
  let preservesFinishing := finishAugmentedJoin_preservesColimits.{u} J
  let G := terminalAugmentation ⋙ extProd ⋙ finishAugmentedJoin
  let preservesJoin : PreservesColimitsOfShape J G := by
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

/-- The simplicial join with a fixed right factor preserves connected colimits. -/
theorem simplicialJoinRight_preservesConnectedColimits (K : SSet.{u}) :
    PreservesColimitsOfShape J (simplicialJoinUnderRight K ⋙ Under.forget K) := by
  let fixed := terminalAugmentation.obj K
  let extProd := (𝟭 AugmentedSSet.{u}).prod' ((Functor.const _).obj fixed) ⋙
    externalProductBifunctor _ _ (Type u)
  let preservesExternalProduct : PreservesColimitsOfShape J extProd := by
    apply preservesColimitsOfShape_of_evaluation
    rintro ⟨i, j⟩
    change PreservesColimitsOfShape J
      ((evaluation _ _).obj i ⋙ tensorRight (fixed.obj j))
    let preservesTensor : PreservesColimitsOfShape J (tensorRight (fixed.obj j)) :=
      preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (fixed.obj j))
    infer_instance
  let preservesAugmentation := terminalAugmentation_preservesConnectedColimits.{u} J
  let preservesFinishing := finishAugmentedJoin_preservesColimits.{u} J
  let G := terminalAugmentation ⋙ extProd ⋙ finishAugmentedJoin
  let preservesJoin : PreservesColimitsOfShape J G := by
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

end Connected

/-- The simplicial join with a fixed left factor preserves pushouts. -/
theorem simplicialJoinLeft_preservesPushouts (K : SSet.{u}) :
    PreservesColimitsOfShape WalkingSpan (simplicialJoinUnderLeft K ⋙ Under.forget K) :=
  simplicialJoinLeft_preservesConnectedColimits WalkingSpan K

/-- The simplicial join with a fixed right factor preserves pushouts. -/
theorem simplicialJoinRight_preservesPushouts (K : SSet.{u}) :
    PreservesColimitsOfShape WalkingSpan (simplicialJoinUnderRight K ⋙ Under.forget K) :=
  simplicialJoinRight_preservesConnectedColimits WalkingSpan K

noncomputable example :
    IsColimit ((simplicialJoinUnderLeft (Δ[0] : SSet.{u}) ⋙ Under.forget _).mapCocone
      (colimit.cocone (parallelPair (SSet.stdSimplex.{u}.δ (0 : Fin 2)) (SSet.stdSimplex.δ 1)))) := by
  let := simplicialJoinLeft_preservesConnectedColimits WalkingParallelPair (Δ[0] : SSet.{u})
  exact isColimitOfPreserves _ (colimit.isColimit _)

end LeanFormalizations.Quasicategories
