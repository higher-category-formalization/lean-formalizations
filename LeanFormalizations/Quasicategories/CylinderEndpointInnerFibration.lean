module

public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import LeanFormalizations.Quasicategories.InternalHomPushout
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Inner fibrancy of the two endpoint evaluations

The two endpoint map on the arrow simplicial set is restriction
along the monomorphism of its two vertices, followed by the
identification of the mapping object out of those vertices with the
product. Base change therefore makes the actual fixed-endpoint fiber
a quasicategory. See HTT Notation 1.2.7.2 and Proposition 1.2.7.3.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

open CartesianMonoidalCategory

/-- The discrete simplicial set of the two ordered endpoints of the interval. -/
abbrev endpointPair : SSet.{u} :=
  (Functor.const _).obj (ULift.{u} Bool)

/-- The inclusion of both discrete endpoints in the standard interval. -/
def endpointInclusion : endpointPair.{u} ⟶ (Δ[1] : SSet.{u}) where
  app d := ↾fun b ↦ if b.down then
      (SSet.const (X := endpointPair) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app d b
    else (SSet.const (X := endpointPair) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app d b
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b⟩
    cases b
    · exact ConcreteCategory.congr_hom
        ((SSet.const (X := endpointPair) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).naturality f) ⟨false⟩
    · exact ConcreteCategory.congr_hom
        ((SSet.const (X := endpointPair) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).naturality f) ⟨true⟩

instance monoEndpointInclusion : Mono endpointInclusion.{u} := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨n⟩⟩
  apply (mono_iff_injective _).2
  rintro ⟨a⟩ ⟨b⟩ h
  cases a <;> cases b
  · rfl
  · have h' := congrArg (fun t : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ t 0) h
    exact (by decide : (0 : Fin 2) ≠ 1) h' |>.elim
  · have h' := congrArg (fun t : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ t 0) h
    exact (by decide : (1 : Fin 2) ≠ 0) h' |>.elim
  · rfl

/-- The cylinder section at one of the discrete endpoints. -/
def discreteEndpoint (b : Bool) (T : SSet.{u}) : T ⟶ endpointPair.{u} ⊗ T :=
  CartesianMonoidalCategory.lift (SSet.const (ULift.up b)) (𝟙 T)

/-- On each endpoint section, the projection to the cylinder parameter is the identity. -/
theorem discreteEndpoint_snd (b : Bool) (T : SSet.{u}) :
    discreteEndpoint b T ≫ CartesianMonoidalCategory.snd endpointPair T = 𝟙 T :=
  CartesianMonoidalCategory.lift_snd _ _

private theorem discreteEndpoint_naturality {T U : SSet.{u}} (b : Bool) (f : T ⟶ U) :
    discreteEndpoint b T ≫ endpointPair.{u} ◁ f = f ≫ discreteEndpoint b U := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [discreteEndpoint]

/-- Maps defined on the discrete endpoint cylinder agree if both restrictions agree. -/
theorem discreteEndpoint_hom_ext {T X : SSet.{u}} {f g : endpointPair.{u} ⊗ T ⟶ X}
    (h₀ : discreteEndpoint false T ≫ f = discreteEndpoint false T ≫ g)
    (h₁ : discreteEndpoint true T ≫ f = discreteEndpoint true T ≫ g) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨b⟩, t⟩
  cases b
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) t
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) t

private def assembleDiscreteEndpoints {T X : SSet.{u}} (l r : T ⟶ X) : endpointPair.{u} ⊗ T ⟶ X where
  app d := ↾fun a ↦ if a.1.down then r.app d a.2 else l.app d a.2
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨b⟩, t⟩
    cases b
    · exact ConcreteCategory.congr_hom (l.naturality f) t
    · exact ConcreteCategory.congr_hom (r.naturality f) t

private theorem discreteEndpoint_assemble_false {T X : SSet.{u}} (l r : T ⟶ X) :
    discreteEndpoint false T ≫ assembleDiscreteEndpoints l r = l := rfl

private theorem discreteEndpoint_assemble_true {T X : SSet.{u}} (l r : T ⟶ X) :
    discreteEndpoint true T ≫ assembleDiscreteEndpoints l r = r := rfl

private def discreteEvaluation (b : Bool) (X : SSet.{u}) : (ihom endpointPair.{u}).obj X ⟶ X :=
  discreteEndpoint b ((ihom endpointPair.{u}).obj X) ≫ (ihom.ev endpointPair.{u}).app X

private theorem discreteEndpoint_uncurry {T X : SSet.{u}} (b : Bool) (f : T ⟶ (ihom endpointPair.{u}).obj X) :
    discreteEndpoint b T ≫ MonoidalClosed.uncurry f = f ≫ discreteEvaluation b X := by
  rw [MonoidalClosed.uncurry_eq, ← Category.assoc, discreteEndpoint_naturality, Category.assoc,
    discreteEvaluation]

private def discreteEvaluationsIso (X : SSet.{u}) : (ihom endpointPair.{u}).obj X ≅ X ⊗ X where
  hom := CartesianMonoidalCategory.lift (discreteEvaluation false X) (discreteEvaluation true X)
  inv := MonoidalClosed.curry (assembleDiscreteEndpoints (fst X X) (snd X X))
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    apply discreteEndpoint_hom_ext
    · rw [discreteEndpoint_uncurry, discreteEndpoint_uncurry, Category.id_comp, Category.assoc,
        ← discreteEndpoint_uncurry, MonoidalClosed.uncurry_curry, discreteEndpoint_assemble_false,
        CartesianMonoidalCategory.lift_fst]
    · rw [discreteEndpoint_uncurry, discreteEndpoint_uncurry, Category.id_comp, Category.assoc,
        ← discreteEndpoint_uncurry, MonoidalClosed.uncurry_curry, discreteEndpoint_assemble_true,
        CartesianMonoidalCategory.lift_snd]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← discreteEndpoint_uncurry,
        MonoidalClosed.uncurry_curry, discreteEndpoint_assemble_false, Category.id_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← discreteEndpoint_uncurry,
        MonoidalClosed.uncurry_curry, discreteEndpoint_assemble_true, Category.id_comp]

/-- Each discrete endpoint section becomes the corresponding interval endpoint. -/
theorem discreteEndpoint_whisker_endpointInclusion (b : Bool) (T : SSet.{u}) :
    discreteEndpoint b T ≫ (endpointInclusion.{u} ▷ T) =
      leftCylinderEndpoint (if b then 1 else 0) T := by
  cases b <;> rfl

private theorem discreteEvaluation_pre_endpointInclusion (b : Bool) (X : SSet.{u}) :
    (MonoidalClosed.pre endpointInclusion.{u}).app X ≫ discreteEvaluation b X =
      arrowEndpoint X (if b then 1 else 0) := by
  rw [← discreteEndpoint_uncurry, MonoidalClosed.uncurry_pre, ← Category.assoc,
    discreteEndpoint_whisker_endpointInclusion, arrowEndpoint]

private theorem arrowEndpoints_eq_pre (X : SSet.{u}) :
    arrowEndpoints X = (MonoidalClosed.pre endpointInclusion.{u}).app X ≫ (discreteEvaluationsIso X).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc]
    change CartesianMonoidalCategory.lift (arrowEndpoint X 0) (arrowEndpoint X 1) ≫ fst X X =
      (MonoidalClosed.pre endpointInclusion.{u}).app X ≫
        CartesianMonoidalCategory.lift (discreteEvaluation false X) (discreteEvaluation true X) ≫ fst X X
    rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
      discreteEvaluation_pre_endpointInclusion]
    rfl
  · rw [Category.assoc]
    change CartesianMonoidalCategory.lift (arrowEndpoint X 0) (arrowEndpoint X 1) ≫ snd X X =
      (MonoidalClosed.pre endpointInclusion.{u}).app X ≫
        CartesianMonoidalCategory.lift (discreteEvaluation false X) (discreteEvaluation true X) ≫ snd X X
    rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
      discreteEvaluation_pre_endpointInclusion]
    rfl

/-- The actual simultaneous endpoint evaluation is an inner fibration for a quasicategory. -/
theorem innerFibration_arrowEndpoints (X : SSet.{u}) [X.Quasicategory] :
    SSet.InnerFibration (arrowEndpoints X) := by
  rw [arrowEndpoints_eq_pre, SSet.innerFibration_iff]
  exact SSet.innerFibrations.comp_mem _ _
    ((SSet.innerFibration_iff ((MonoidalClosed.pre endpointInclusion).app X)).mp inferInstance)
    (rlp_of_isIso SSet.innerHornInclusions _)

/-- Restriction to the actual pair of endpoints is an isofibration for a quasicategory. -/
theorem quasicategoryIsofibrations_arrowEndpoints (X : SSet.{u}) [X.Quasicategory] :
    SSet.quasicategoryIsofibrations (arrowEndpoints X) := by
  rw [arrowEndpoints_eq_pre]
  exact SSet.quasicategoryIsofibrations.comp_mem _ _
    (quasicategoryIsofibrations_pre_of_mono endpointInclusion X)
    (SSet.quasicategoryIsofibrations.of_isIso _)

/-- Simultaneous endpoint evaluation on a Kan complex is a Kan fibration. -/
theorem fibration_arrowEndpoints (X : SSet.{u}) [X.KanComplex] :
    Fibration (arrowEndpoints X) := by
  rw [arrowEndpoints_eq_pre]
  infer_instance

/-- The actual strict fixed-endpoint cylinder fiber is a quasicategory. -/
theorem cylinderMappingFiber_quasicategory {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    (cylinderMappingFiber x y).Quasicategory := by
  let p : (Δ[0] : SSet.{u}) ⟶ X ⊗ X := SSet.const (Y := X ⊗ X) (x, y)
  have hp : SSet.InnerFibration (pullback.snd (arrowEndpoints X) p) :=
    (SSet.innerFibration_iff _).2 (SSet.innerFibrations.of_isPullback
      (IsPullback.of_hasPullback (arrowEndpoints X) p)
      ((SSet.innerFibration_iff (arrowEndpoints X)).mp (innerFibration_arrowEndpoints X)))
  exact (SSet.quasicategory_iff_of_isTerminal (pullback.snd (arrowEndpoints X) p)
    SSet.stdSimplex.isTerminalObj₀).2 hp

end

end LeanFormalizations.Quasicategories
