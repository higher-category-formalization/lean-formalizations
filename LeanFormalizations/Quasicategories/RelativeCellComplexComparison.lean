module

public import LeanFormalizations.Quasicategories.StrictBatchComparison
public import LeanFormalizations.Quasicategories.OrdinaryStrictExtension
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic

/-!
# Strict extensions along actual relative cell complexes

The original relative extension diagram of a supplied relative cell complex
is obtained by restricting its global labels and lower functor along the
specified colimit inclusions. The strict extension comparison at a successor
uses the actual simultaneous attachment. The bottom isomorphism and the
given well-order-continuous colimit then yield the original comparison
at all stages and at the full relative cell complex.

This is the fixed-label relative-cell portion of the corrected proof of
HTT A.3.2.24, printed pp. 867–868.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra EnrichedCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u w v t

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison SimplicialWalkingArrow InverseLimitMatching
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

section BatchSuccessor

variable {J : Type w} [LinearOrder J] [SuccOrder J] [HasLimitsOfSize.{w,w} SSet.{u}]
  {R C D : SCat.{u}} {p : C ⟶ D} {F : J ⥤ SCat.{u}} (d : RelativeBoundaryDiagram F R p)
  {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')

namespace RelativeBoundaryDiagram

/-- A supplied simultaneous walking-arrow attachment gives all five
comparison properties at a genuine successor, using the actual compatible
stage boundaries and both original target comparisons. -/
theorem successorBatchComparison (j : J) (hj : ¬ IsMax j)
    {α : Type v} {K L : α → SSet.{u}} {r : ∀ a, K a ⟶ L a}
    (c : AttachCells.{t} (fun a ↦ walkingSimplicialArrow.map (r a)) (F.map (homOfLE (Order.le_succ j))))
    (hm : ∀ a, Mono (r a)) (localData : LocalKanComparison w)
    (prev : d.StageComparison w j) : d.StageComparison w (Order.succ j) := by
  let a : j ⟶ Order.succ j := homOfLE (Order.le_succ j)
  let d' := d.targetDiagram w
  let _ : Fibration (d.inverseDiagram.map a.op) := strictSourceMap_batch_fibration c
    (d.boundary j) (d.boundary (Order.succ j)) (d.labels_comp a) (d.source_comp a)
    rfl (d.lower_comp a).symm hm localData.sourceFibration
  let _ : Fibration (d'.inverseDiagram.map a.op) := strictSourceMap_batch_fibration c
    (d'.boundary j) (d'.boundary (Order.succ j)) (d'.labels_comp a) (d'.source_comp a)
    rfl (d'.lower_comp a).symm hm localData.targetFibration
  let _ := prev.sourceKan
  let _ := prev.targetKan
  have hKan : (d.inverseDiagram.obj (op (Order.succ j))).KanComplex :=
    isFibrant_of_fibration (d.inverseDiagram.map a.op)
  have hKan' : (d'.inverseDiagram.obj (op (Order.succ j))).KanComplex :=
    isFibrant_of_fibration (d'.inverseDiagram.map a.op)
  have hInv : HasSimplicialHomotopyInverse ((d.inverseTargetMap w).app (op (Order.succ j))) :=
    strictSourceMap_batch_inverse c (d.boundary j) (d.boundary (Order.succ j))
      (d.labels_comp a) (d.source_comp a) rfl (d.lower_comp a).symm hm w
      (d'.boundary j) (d'.boundary (Order.succ j)) rfl rfl rfl rfl localData
      (hKanX := prev.sourceKan) (hKanX' := prev.targetKan) prev.inverse
  exact ⟨hKan, hKan', matchingMap_succ_fibration _ j hj, matchingMap_succ_fibration _ j hj, hInv⟩

end RelativeBoundaryDiagram
end BatchSuccessor

section Presentation

variable {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {A B C D : SCat.{u}} {f : A ⟶ B} {p : C ⟶ D} {φ : B → C}
  (c : CategoryTheory.TransfiniteCompositionOfShape J f) (b : RelativeBoundary f p φ)

/-- The original common source leg into a stage of the supplied presentation. -/
abbrev transfiniteSource (j : J) : A ⟶ c.F.obj j :=
  c.isoBot.inv ≫ c.F.map (homOfLE bot_le)

/-- Inclusion of each stage into the actual colimit preserves the original
overall source morphism. -/
theorem transfiniteSource_incl (j : J) : transfiniteSource c j ≫ c.incl.app j = f := by
  rw [transfiniteSource, Category.assoc]
  have he := c.incl.naturality (homOfLE (show (⊥ : J) ≤ j from bot_le))
  change c.F.map (homOfLE bot_le) ≫ c.incl.app j = c.incl.app ⊥ ≫ 𝟙 B at he
  have he' := he.trans (Category.comp_id (c.incl.app ⊥))
  rw [he', c.fac]

/-- Restrict the original relative boundary data along the actual colimit
inclusions of the supplied transfinite composition. -/
@[expose] def transfiniteBoundaryDiagram : RelativeBoundaryDiagram c.F A p where
  source :=
    { app := transfiniteSource c
      naturality := by
        intro j k a
        change 𝟙 A ≫ (c.isoBot.inv ≫ c.F.map (homOfLE bot_le)) =
          (c.isoBot.inv ≫ c.F.map (homOfLE bot_le)) ≫ c.F.map a
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
        rfl }
  labels j := φ ∘ (c.incl.app j).obj
  labels_comp := by
    intro j k a
    have he := c.incl.naturality a
    change c.F.map a ≫ c.incl.app k = c.incl.app j ≫ 𝟙 B at he
    exact congrArg (fun t : c.F.obj j ⟶ B ↦ φ ∘ t.obj) (he.trans (Category.comp_id (c.incl.app j)))
  old := b.old
  old_obj j := b.old_obj.trans (congrArg (fun t : A ⟶ B ↦ φ ∘ t.obj) (transfiniteSource_incl c j).symm)
  lower := c.incl ≫ (Functor.const J).map b.lower
  lower_obj j := congrArg (· ∘ (c.incl.app j).obj) b.lower_obj

/-- Its original global cocone carries precisely the supplied boundary data. -/
theorem transfiniteBoundary_compatible :
    (transfiniteBoundaryDiagram c b).CompatibleCocone (Cocone.mk B c.incl) b where
  source := transfiniteSource_incl c
  labels _ := rfl
  old := rfl
  lower _ := rfl

/-- The source map at the bottom is precisely the inverse of the specified
bottom isomorphism. -/
theorem transfiniteSource_bot : transfiniteSource c (⊥ : J) = c.isoBot.inv := by
  change c.isoBot.inv ≫ c.F.map (𝟙 (⊥ : J)) = _
  rw [c.F.map_id, Category.comp_id]

/-- Compatibility of the original two strict boundary legs gives compatibility
at the supplied bottom of the presentation. -/
theorem transfiniteBoundary_bot (h : b.old ≫ p = f ≫ b.lower) :
    (transfiniteBoundaryDiagram c b).old ≫ p =
      (transfiniteBoundaryDiagram c b).source.app ⊥ ≫ (transfiniteBoundaryDiagram c b).lower.app ⊥ := by
  change b.old ≫ p = transfiniteSource c ⊥ ≫ (c.incl.app ⊥ ≫ b.lower)
  rw [← Category.assoc, transfiniteSource_incl, h]

end Presentation

section RelativeCellComplex

variable {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  [HasLimitsOfSize.{w,w} SSet.{u}]
  {A B C D : SCat.{u}} {f : A ⟶ B} {p : C ⟶ D} {φ : B → C}
  {α : J → Type v} {K L : ∀ j, α j → SSet.{u}} {r : ∀ j a, K j a ⟶ L j a}
  (c : RelativeCellComplex.{t} (fun j a ↦ walkingSimplicialArrow.map (r j a)) f)
  (b : RelativeBoundary f p φ)
  {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')
  (hm : ∀ j a, Mono (r j a)) (h : b.old ≫ p = f ≫ b.lower)
  (localData : RelativeBoundaryDiagram.LocalKanComparison w)

include hm h localData in
/-- The actual inverse strict extension diagrams associated to a supplied
relative cell complex of walking-arrow monos satisfy the stage comparison
properties, including the original matching maps. -/
theorem relativeCellComplexStageComparison (j : J) :
    (transfiniteBoundaryDiagram c.toTransfiniteCompositionOfShape b).StageComparison w j := by
  let tc := c.toTransfiniteCompositionOfShape
  let d := transfiniteBoundaryDiagram tc b
  let _ : IsIso (d.source.app ⊥) := by
    change IsIso (transfiniteSource tc ⊥)
    rw [transfiniteSource_bot]
    infer_instance
  exact d.wellOrderedComparison_of_successor w (transfiniteBoundary_bot tc b h)
    (fun a ha ih ↦ d.successorBatchComparison w a ha (c.attachCells a ha) (hm a) localData ih) j

include c hm h localData in
/-- The original global target change of strict relative extensions has a
simplicial homotopy inverse for any supplied relative cell complex of
walking-arrow monos. The global cocone and bottom identification are those
of the given complex. -/
theorem relativeCellComplexComparison :
    HasSimplicialHomotopyInverse (strictTargetMap w b (targetBoundary w b) rfl rfl) :=
  (transfiniteBoundaryDiagram c.toTransfiniteCompositionOfShape b).globalComparison_of_stageComparison w
    (relativeCellComplexStageComparison c b w hm h localData) c.isColimit
    (transfiniteBoundary_compatible c.toTransfiniteCompositionOfShape b)

include c hm h localData in
/-- A chosen ordinary strict diagonal on the compared side yields an ordinary
strict diagonal on the original side of the actual relative cell complex.
The original fixed object function and both original triangles are the fields
of the resulting ordinary extension. -/
theorem relativeCellComplex_existsOrdinaryExtension (β : OrdinaryExtension (targetBoundary w b)) :
    Nonempty (OrdinaryExtension b) :=
  ordinaryExtension_of_targetMap_inverse w b (targetBoundary w b) rfl rfl
    (relativeCellComplexComparison c b w hm h localData) β

end RelativeCellComplex
end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
