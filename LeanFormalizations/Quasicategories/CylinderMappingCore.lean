module

public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence

import LeanFormalizations.Quasicategories.FunctionSpaceEquivalenceCore

/-!
# Endpoints of the core of the arrow quasicategory

Cisinski, *Higher Categories and Homotopical Algebra*, §3.7.1. The two
squares in (3.7.1.2) factor the actual fixed-endpoint pullback through
the core of the arrow quasicategory and the product of the vertex cores.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd lift hom_ext)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Evaluate a simplex of the actual core of the arrow space at both endpoints. -/
@[expose]
def arrowEndpointsCore (X : SSet.{u}) :
    (equivalenceCore ((ihom (Δ[1] : SSet.{u})).obj X) : SSet.{u}) ⟶
      (equivalenceCore X : SSet.{u}) ⊗ (equivalenceCore X : SSet.{u}) :=
  lift (equivalenceCoreMap (arrowEndpoint X 0)) (equivalenceCoreMap (arrowEndpoint X 1))

private theorem arrowEndpointsCore_comp_inclusions (X : SSet.{u}) :
    arrowEndpointsCore X ≫ ((equivalenceCore X).ι ⊗ₘ (equivalenceCore X).ι) =
      (equivalenceCore ((ihom (Δ[1] : SSet.{u})).obj X)).ι ≫ arrowEndpoints X := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      arrowEndpointsCore, arrowEndpoints, CartesianMonoidalCategory.lift_fst_assoc,
      equivalenceCoreMap_ι, CartesianMonoidalCategory.lift_fst]
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      arrowEndpointsCore, arrowEndpoints, CartesianMonoidalCategory.lift_snd_assoc,
      equivalenceCoreMap_ι, CartesianMonoidalCategory.lift_snd]

private theorem mono_tensor_coreInclusions (X : SSet.{u}) :
    Mono ((equivalenceCore X).ι ⊗ₘ (equivalenceCore X).ι) := by
  constructor
  intro T f g h
  apply CartesianMonoidalCategory.hom_ext
  · apply (cancel_mono (equivalenceCore X).ι).1
    simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst] using
      congrArg (· ≫ fst X X) h
  · apply (cancel_mono (equivalenceCore X).ι).1
    simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd] using
      congrArg (· ≫ snd X X) h

/-- The right square of (3.7.1.2). An arrow-space simplex belongs to the
core exactly when its two vertex evaluations belong to the core. -/
theorem isPullback_arrowEndpointsCore (X : SSet.{u}) [X.Quasicategory] :
    IsPullback (equivalenceCore ((ihom (Δ[1] : SSet.{u})).obj X)).ι
      (arrowEndpointsCore X) (arrowEndpoints X)
      ((equivalenceCore X).ι ⊗ₘ (equivalenceCore X).ι) := by
  let Y : SSet.{u} := equivalenceCore X
  let p := arrowEndpoints X
  let j := (equivalenceCore X).ι ⊗ₘ (equivalenceCore X).ι
  have hRange (s : PullbackCone p j) :
      Subcomplex.range s.fst ≤ equivalenceCore ((ihom (Δ[1] : SSet.{u})).obj X) := by
    rw [equivalenceCore_ihom_eq_iInf_evaluation_preimage, le_iInf_iff]
    intro a
    let i := stdSimplex.obj₀Equiv a
    have ha : stdSimplex.obj₀Equiv.symm i = a := Equiv.symm_apply_apply _ _
    rw [← ha, show PointwiseIsomorphisms.evaluation Δ[1] X (stdSimplex.obj₀Equiv.symm i) =
      arrowEndpoint X i from rfl, ← Subcomplex.image_le_iff, ← Subcomplex.range_comp]
    have h₀ : s.fst ≫ arrowEndpoint X 0 = s.snd ≫ fst Y Y ≫ (equivalenceCore X).ι := by
      simpa only [Category.assoc, p, j, CartesianMonoidalCategory.tensorHom_fst, arrowEndpoints,
        CartesianMonoidalCategory.lift_fst] using congrArg (· ≫ fst X X) s.condition
    have h₁ : s.fst ≫ arrowEndpoint X 1 = s.snd ≫ snd Y Y ≫ (equivalenceCore X).ι := by
      simpa only [Category.assoc, p, j, CartesianMonoidalCategory.tensorHom_snd, arrowEndpoints,
        CartesianMonoidalCategory.lift_snd] using congrArg (· ≫ snd X X) s.condition
    have hCases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hCases i with hi | hi
    · rw [hi, h₀]
      rintro n _ ⟨σ, rfl⟩
      exact (((s.snd ≫ fst Y Y).app n) σ).property
    · rw [hi, h₁]
      rintro n _ ⟨σ, rfl⟩
      exact (((s.snd ≫ snd Y Y).app n) σ).property
  let desc (s : PullbackCone p j) := Subcomplex.lift s.fst (hRange s)
  have hfst (s : PullbackCone p j) : desc s ≫ (equivalenceCore ((ihom (Δ[1] : SSet.{u})).obj X)).ι = s.fst :=
    Subcomplex.lift_ι _ _
  have hsnd (s : PullbackCone p j) : desc s ≫ arrowEndpointsCore X = s.snd := by
    let : Mono j := mono_tensor_coreInclusions X
    apply (cancel_mono j).1
    change (desc s ≫ arrowEndpointsCore X) ≫
      ((equivalenceCore X).ι ⊗ₘ (equivalenceCore X).ι) = s.snd ≫ j
    rw [Category.assoc, arrowEndpointsCore_comp_inclusions, ← Category.assoc, hfst]
    exact s.condition
  let w : CommSq (equivalenceCore ((ihom (Δ[1] : SSet.{u})).obj X)).ι (arrowEndpointsCore X) p j :=
    ⟨(arrowEndpointsCore_comp_inclusions X).symm⟩
  refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk w.w desc hfst hsnd
    (fun s m hm _ ↦ ?_))
  exact (cancel_mono (equivalenceCore ((ihom (Δ[1] : SSet.{u})).obj X)).ι).1
    (hm.trans (hfst s).symm)

private def coreTensorSquareComparison (X : SSet.{u}) :
    (equivalenceCore (X ⊗ X) : SSet.{u}) ⟶ (equivalenceCore X : SSet.{u}) ⊗
      (equivalenceCore X : SSet.{u}) :=
  lift (equivalenceCoreMap (fst X X)) (equivalenceCoreMap (snd X X))

private theorem coreTensorSquareComparison_comp_inclusions (X : SSet.{u}) :
    coreTensorSquareComparison X ≫ ((equivalenceCore X).ι ⊗ₘ (equivalenceCore X).ι) =
      (equivalenceCore (X ⊗ X)).ι := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      coreTensorSquareComparison, CartesianMonoidalCategory.lift_fst_assoc, equivalenceCoreMap_ι]
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      coreTensorSquareComparison, CartesianMonoidalCategory.lift_snd_assoc, equivalenceCoreMap_ι]

private theorem isIso_coreTensorSquareComparison (X : SSet.{u}) [X.Quasicategory] :
    IsIso (coreTensorSquareComparison X) := by
  let Y := (equivalenceCore X : SSet.{u})
  let j := (equivalenceCore X).ι ⊗ₘ (equivalenceCore X).ι
  let : Y.KanComplex := kanComplex_equivalenceCore X
  let : Fibration (fst Y Y) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct Y Y) terminalIsTerminal).flip
      ((SSet.modelCategoryQuillen.fibration_iff (terminal.from Y)).1 inferInstance))
  let : (Y ⊗ Y).KanComplex := isFibrant_of_fibration (fst Y Y)
  let inv := (equivalenceCoreLiftEquiv (Y ⊗ Y) (X ⊗ X)).symm j
  have hinv : inv ≫ (equivalenceCore (X ⊗ X)).ι = j :=
    (equivalenceCoreLiftEquiv (Y ⊗ Y) (X ⊗ X)).apply_symm_apply j
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply (cancel_mono (equivalenceCore (X ⊗ X)).ι).1
    rw [Category.assoc, hinv, coreTensorSquareComparison_comp_inclusions, Category.id_comp]
  · let : Mono j := mono_tensor_coreInclusions X
    apply (cancel_mono j).1
    rw [Category.assoc, coreTensorSquareComparison_comp_inclusions, hinv, Category.id_comp]

/-- The middle vertical map of Cisinski's diagram is a Kan fibration. -/
theorem fibration_arrowEndpointsCore (X : SSet.{u}) [X.Quasicategory] :
    Fibration (arrowEndpointsCore X) := by
  let : (X ⊗ X).Quasicategory := quasicategory_tensorSquare X
  have hp := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations (arrowEndpoints X)
    (quasicategoryIsofibrations_arrowEndpoints X)
  let : IsIso (coreTensorSquareComparison X) := isIso_coreTensorSquareComparison X
  have h : equivalenceCoreMap (arrowEndpoints X) ≫ coreTensorSquareComparison X =
      arrowEndpointsCore X := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, coreTensorSquareComparison, arrowEndpointsCore,
        CartesianMonoidalCategory.lift_fst]
      change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
        equivalenceCoreFunctor.map _
      rw [← equivalenceCoreFunctor.map_comp, arrowEndpoints, CartesianMonoidalCategory.lift_fst]
    · simp only [Category.assoc, coreTensorSquareComparison, arrowEndpointsCore,
        CartesianMonoidalCategory.lift_snd]
      change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
        equivalenceCoreFunctor.map _
      rw [← equivalenceCoreFunctor.map_comp, arrowEndpoints, CartesianMonoidalCategory.lift_snd]
  rw [← h, SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.comp_mem _ _
    ((SSet.modelCategoryQuillen.fibration_iff _).1 hp) (MorphismProperty.rlp_of_isIso _ _)

private def pointInCore {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ (equivalenceCore X : SSet.{u}) :=
  letI : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  (equivalenceCoreLiftEquiv _ X).symm (SSet.const x)

/-- The bottom left point of (3.7.1.2) has the same specified endpoints in the cores. -/
def cylinderCoreEndpointPoint {X : SSet.{u}} (x y : X _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ (equivalenceCore X : SSet.{u}) ⊗ (equivalenceCore X : SSet.{u}) :=
  lift (pointInCore x) (pointInCore y)

/-- Including the two cores carries the point to the original fixed endpoints. -/
theorem cylinderCoreEndpointPoint_comp_inclusions {X : SSet.{u}} (x y : X _⦋0⦌) :
    cylinderCoreEndpointPoint x y ≫ ((equivalenceCore X).ι ⊗ₘ (equivalenceCore X).ι) =
      SSet.const (Y := X ⊗ X) (x, y) := by
  have hp (z : X _⦋0⦌) : pointInCore z ≫ (equivalenceCore X).ι = SSet.const z := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    exact (equivalenceCoreLiftEquiv _ X).apply_symm_apply _
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, cylinderCoreEndpointPoint,
      CartesianMonoidalCategory.lift_fst_assoc, hp]
    rfl
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, cylinderCoreEndpointPoint,
      CartesianMonoidalCategory.lift_snd_assoc, hp]
    rfl

/-- The projection from the fixed-endpoint mapping space to the specified point. -/
@[expose]
def cylinderEndpointProjection {X : SSet.{u}} (x y : X _⦋0⦌) :
    cylinderMappingFiber x y ⟶ (Δ[0] : SSet.{u}) :=
  pullback.snd (arrowEndpoints X) (SSet.const (Y := X ⊗ X) (x, y))

/-- The original endpoint pullback (3.7.1.1). -/
theorem isPullback_cylinderEndpoints {X : SSet.{u}} (x y : X _⦋0⦌) :
    IsPullback (cylinderMappingFiberInclusion x y)
      (cylinderEndpointProjection x y) (arrowEndpoints X)
      (SSet.const (Y := X ⊗ X) (x, y)) :=
  IsPullback.of_hasPullback _ _

private theorem isPullback_cylinderEndpoints_composite {X : SSet.{u}} (x y : X _⦋0⦌) :
    IsPullback (cylinderMappingFiberInclusion x y)
      (cylinderEndpointProjection x y) (arrowEndpoints X)
      (cylinderCoreEndpointPoint x y ≫ ((equivalenceCore X).ι ⊗ₘ (equivalenceCore X).ι)) := by
  rw [cylinderCoreEndpointPoint_comp_inclusions]
  exact isPullback_cylinderEndpoints x y

/-- The top left map of (3.7.1.2), obtained by factoring the actual
fixed-endpoint inclusion through the core of the arrow quasicategory. -/
def cylinderMappingFiberToArrowCore {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    cylinderMappingFiber x y ⟶ (equivalenceCore ((ihom (Δ[1] : SSet.{u})).obj X) : SSet.{u}) :=
  (isPullback_arrowEndpointsCore X).lift
    (cylinderMappingFiberInclusion x y)
    (cylinderEndpointProjection x y ≫ cylinderCoreEndpointPoint x y)
    ((isPullback_cylinderEndpoints_composite x y).w.trans (Category.assoc _ _ _).symm)

/-- The top two arrows compose to the original inclusion from (3.7.1.1). -/
theorem cylinderMappingFiberToArrowCore_ι {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    cylinderMappingFiberToArrowCore x y ≫ (equivalenceCore ((ihom (Δ[1] : SSet.{u})).obj X)).ι =
      cylinderMappingFiberInclusion x y :=
  (isPullback_arrowEndpointsCore X).lift_fst _ _ _

/-- The left square of (3.7.1.2) is the fiber of the actual core endpoint map. -/
theorem isPullback_cylinderMappingFiberToArrowCore {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) :
    IsPullback (cylinderMappingFiberToArrowCore x y) (cylinderEndpointProjection x y)
      (arrowEndpointsCore X) (cylinderCoreEndpointPoint x y) :=
  (isPullback_cylinderEndpoints_composite x y).of_right' (isPullback_arrowEndpointsCore X)

/-- The left vertical map of Cisinski's diagram is a Kan fibration. -/
theorem fibration_cylinderEndpointProjection {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    Fibration (cylinderEndpointProjection x y) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback (isPullback_cylinderMappingFiberToArrowCore x y)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_arrowEndpointsCore X)))

end

end LeanFormalizations.Quasicategories
