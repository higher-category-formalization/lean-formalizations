module

public import LeanFormalizations.Quasicategories.StrictBatchComparison
public import LeanFormalizations.Quasicategories.ObjectCellComparison
public import LeanFormalizations.Quasicategories.WalkingCellComparison

/-!
# Strict relative extension at mixed generating attachments

An actual simultaneous cell attachment has the original new and matching
mapping-space product fans, independently of the shapes of its individual
cells. Componentwise comparisons therefore combine the empty-to-point
generator and the walking-arrow boundary generators in the same attachment.
With fixed object labels, the object generator contributes a terminal space,
while the walking generators contribute their original hom powers and
matching pullbacks.

The generic strict successor pullback applies without reordering the given
mixed batch. This is the simultaneous-generators successor of the corrected
fixed-label argument for HTT A.3.2.24.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra EnrichedCategory SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

section Products

variable {α : Type v} {A B : α → SCat.{u}} {g : ∀ a, A a ⟶ B a} {X Y C D : SCat.{u}}
  {f : X ⟶ Y} (c : AttachCells.{w} g f) (φ : c.cofan₂.pt → C) (p : C ⟶ D)

/-- Componentwise Kan new-cell spaces make the original new-piece space Kan. -/
theorem batchNew_kan (h : ∀ a : c.ι, (space (cellLabels c φ a)).KanComplex) : (space φ).KanComplex :=
  kanComplex_of_limit_fan (newCellFanIsLimit c φ) h

/-- Componentwise Kan matching spaces make the original aggregate matching
space Kan. -/
theorem batchMatching_kan
    (h : ∀ a : c.ι, (enrichedMatching (g (c.π a)) p (cellLabels c φ a)).KanComplex) :
    (enrichedMatching c.m p φ).KanComplex :=
  kanComplex_of_limit_fan (matchingCellFanIsLimit c φ p) h

/-- The actual aggregate comparison is fibrational if its individual original
matching comparisons are fibrational. -/
theorem batchComparison_fibration
    (h : ∀ a : c.ι, Fibration (enrichedComparison (g (c.π a)) p (cellLabels c φ a))) :
    Fibration (enrichedComparison c.m p φ) :=
  fibration_of_limit_fans (newCellFanIsLimit c φ) (matchingCellFanIsLimit c φ p)
    (enrichedComparison c.m p φ) (fun a ↦ enrichedComparison (g (c.π a)) p (cellLabels c φ a))
    (matchingCellProjection_comparison c φ p) h

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p')

/-- Postcomposition commutes with each actual new-piece restriction. -/
theorem newCellProjection_target (a : c.ι) :
    post φ u₀ ≫ newCellProjection c (u₀.obj ∘ φ) a =
      newCellProjection c φ a ≫ post (cellLabels c φ a) u₀ :=
  (pre_post (c.cofan₂.inj a) u₀ φ).symm

/-- Componentwise homotopy invertibility implies homotopy invertibility of
the actual upper change of target. -/
theorem batchNewTarget_inverse
    (h : ∀ a : c.ι, HasSimplicialHomotopyInverse (post (cellLabels c φ a) u₀)) :
    HasSimplicialHomotopyInverse (post φ u₀) :=
  hasSimplicialHomotopyInverse_of_limit_fans (newCellFanIsLimit c φ) (newCellFanIsLimit c (u₀.obj ∘ φ))
    (post φ u₀) (fun a ↦ post (cellLabels c φ a) u₀) (newCellProjection_target c φ) h

/-- Componentwise homotopy invertibility implies homotopy invertibility of
the actual aggregate matching target change. -/
theorem batchMatchingTarget_inverse
    (h : ∀ a : c.ι, HasSimplicialHomotopyInverse (enrichedMatchingTargetMap (g (c.π a)) w (cellLabels c φ a))) :
    HasSimplicialHomotopyInverse (enrichedMatchingTargetMap c.m w φ) :=
  hasSimplicialHomotopyInverse_of_limit_fans (matchingCellFanIsLimit c φ p) (matchingCellFanIsLimit c (u₀.obj ∘ φ) p')
    (enrichedMatchingTargetMap c.m w φ) (fun a ↦ enrichedMatchingTargetMap (g (c.π a)) w (cellLabels c φ a))
    (matchingCellProjection_target c φ w) h

end Products

section Generators

variable {A B C D : SCat.{u}} {f : A ⟶ B} (hg : generatingCofibrations f)
  (φ : B → C) (p : C ⟶ D)

include hg in
/-- With local Kan homs, the original new-piece space of either literal
generating cofibration is Kan at its fixed labels. -/
theorem generatingCellNew_kan (hC : ∀ x y : C, (x ⟶[SSet] y).KanComplex) : (space φ).KanComplex := by
  cases hg with
  | object => exact objectNew_kan φ
  | boundary n => exact walkingCellNew_kan φ hC

include hg in
/-- The original matching space of either literal generator is Kan for
locally Kan source and lower target. -/
theorem generatingCellMatching_kan (hC : ∀ x y : C, (x ⟶[SSet] y).KanComplex)
    (hD : ∀ x y : D, (x ⟶[SSet] y).KanComplex) : (enrichedMatching f p φ).KanComplex := by
  cases hg with
  | object => exact objectMatching_kan p φ
  | boundary n => exact walkingCellMatching_kan (∂Δ[n].ι) p φ hC hD

include hg in
/-- The original comparison of either literal generator is fibrational under
homwise fibrations of the target functor. -/
theorem generatingCellComparison_fibration (hp : ∀ x y : C, Fibration (p.map x y)) :
    Fibration (enrichedComparison f p φ) := by
  cases hg with
  | object => exact objectComparison_fibration p φ
  | boundary n => exact walkingCellComparison_fibration (∂Δ[n].ι) p φ hp

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')

include hg in
/-- The original upper comparison of either literal generator inherits
homotopy inverses on the original homs. -/
theorem generatingCellNewTarget_inverse (hu : ∀ x y : C, HasSimplicialHomotopyInverse (u₀.map x y)) :
    HasSimplicialHomotopyInverse (post φ u₀) := by
  cases hg with
  | object => exact objectNewTarget_inverse φ u₀
  | boundary n => exact walkingCellNewTarget_inverse φ u₀ hu

include hg in
/-- The original matching target change of either literal generator inherits
the local Kan comparison. -/
theorem generatingCellMatchingTarget_inverse (localData : RelativeBoundaryDiagram.LocalKanComparison w) :
    HasSimplicialHomotopyInverse (enrichedMatchingTargetMap f w φ) := by
  cases hg with
  | object => exact objectMatchingTarget_inverse w φ
  | boundary n => exact walkingCellMatchingTarget_inverse (∂Δ[n].ι) w φ localData

end Generators

section MixedBatch

variable {α : Type v} {A B : α → SCat.{u}} {g : ∀ a, A a ⟶ B a} {X Y R C D : SCat.{u}}
  {f : X ⟶ Y} (c : AttachCells.{w} g f)
  {k : R ⟶ X} {p : C ⟶ D} {φ : Y → C} (b : RelativeBoundary (k ≫ f) p φ)
  (hg : ∀ a : c.ι, generatingCofibrations (g (c.π a)))

include c hg in
/-- The original strict restriction through a supplied batch of literal
generating cofibrations is fibrational, including mixed object/arrow cells. -/
theorem generatingBatchStage_fibration (hp : ∀ x y : C, Fibration (p.map x y)) :
    Fibration (stageRestriction f b) := by
  let labels := φ ∘ c.g₂.obj
  let _ : Fibration (enrichedComparison c.m p labels) :=
    batchComparison_fibration c labels p (fun a ↦ generatingCellComparison_fibration (hg a) _ p hp)
  exact enrichedStage_fibration c.isPushout.flip b

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')
  (b' : RelativeBoundary (k ≫ f) p' (u₀.obj ∘ φ)) (ho : b'.old = b.old ≫ u₀) (hl : b'.lower = b.lower ≫ v₀)

include c hg in
/-- The original strict target comparison through a supplied mixed batch of
literal generators is homotopy invertible under the actual local Kan
comparison and a homotopy inverse on the old strict comparison. -/
theorem generatingBatchTarget_inverse (localData : RelativeBoundaryDiagram.LocalKanComparison w)
    [(strictExtensionSpace (shrinkBoundary f b)).KanComplex]
    [(strictExtensionSpace (shrinkBoundary f b')).KanComplex]
    (hOld : HasSimplicialHomotopyInverse (stageTargetMap w f b b' ho hl)) :
    HasSimplicialHomotopyInverse (strictTargetMap w b b' ho hl) := by
  let labels := φ ∘ c.g₂.obj
  let labels' := u₀.obj ∘ labels
  let _ : (space labels).KanComplex :=
    batchNew_kan c labels (fun a ↦ generatingCellNew_kan (hg a) _ localData.sourceKan)
  let _ : (space labels').KanComplex :=
    batchNew_kan c labels' (fun a ↦ generatingCellNew_kan (hg a) _ localData.targetKan)
  let _ : (enrichedMatching c.m p labels).KanComplex :=
    batchMatching_kan c labels p (fun a ↦ generatingCellMatching_kan (hg a) _ p localData.sourceKan localData.lowerKan)
  let _ : (enrichedMatching c.m p' labels').KanComplex :=
    batchMatching_kan c labels' p' (fun a ↦ generatingCellMatching_kan (hg a) _ p' localData.targetKan localData.lowerTargetKan)
  let _ : Fibration (enrichedComparison c.m p labels) :=
    batchComparison_fibration c labels p (fun a ↦ generatingCellComparison_fibration (hg a) _ p localData.sourceFibration)
  let _ : Fibration (enrichedComparison c.m p' labels') :=
    batchComparison_fibration c labels' p' (fun a ↦ generatingCellComparison_fibration (hg a) _ p' localData.targetFibration)
  have hNew := batchNewTarget_inverse (u₀ := u₀) c labels
    (fun a ↦ generatingCellNewTarget_inverse (hg a) _ localData.upperInverse)
  have hMatching := batchMatchingTarget_inverse c labels p w
    (fun a ↦ generatingCellMatchingTarget_inverse (hg a) _ p w localData)
  exact enrichedStageTarget_inverse w c.isPushout.flip b b' ho hl hOld hNew hMatching

end MixedBatch
end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
