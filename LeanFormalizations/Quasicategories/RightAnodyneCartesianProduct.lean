module

public import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
public import LeanFormalizations.Quasicategories.FibrationDuality

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Cartesian pushout-products and right fibrations

Simplicial reversal transports the actual Cartesian pushout-product
and exchanges the right and left lifting classes. The pushout-product
and internal-hom adjunction gives the right-fibration comparisons.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem leftAnodyneExtensions_op_of_rightAnodyne {A B : SSet.{u}} (i : A ⟶ B)
    (hi : rightAnodyneExtensions i) : leftAnodyneExtensions (SSet.opFunctor.map i) := by
  intro X Y q hq
  let F := SSet.opEquivalence.{u}.functor
  let e : Arrow.mk (F.map (F.map q)) ≅ Arrow.mk q :=
    Arrow.isoMk (SSet.opFunctorCompOpFunctorIso.app X) (SSet.opFunctorCompOpFunctorIso.app Y)
      (SSet.opFunctorCompOpFunctorIso.hom.naturality q).symm
  have hr := hi _ ((leftFibrations_iff_op_rightFibrations q).1 hq)
  exact (HasLiftingProperty.iff_of_arrow_iso_right _ e).1
    ((F.hasLiftingProperty_iff_of_isEquivalence i (F.map q)).2 hr)

/-- The Cartesian pushout-product of a monomorphism and a right-anodyne
map is right anodyne, the dual of HTT Corollary 2.1.2.7. -/
theorem rightAnodyneExtensions_cartesianPushoutProduct {A B C D : SSet.{u}}
    {i : A ⟶ B} [Mono i] {j : C ⟶ D} (hj : rightAnodyneExtensions j)
    (sq : (curriedTensor SSet).PushoutObjObj i j) : rightAnodyneExtensions sq.ι := by
  let F := SSet.opEquivalence.{u}.functor
  let sq' : (curriedTensor SSet).PushoutObjObj (F.map i) (F.map j) :=
    { pt := F.obj sq.pt
      inl := F.map sq.inl
      inr := F.map sq.inr
      isPushout := sq.isPushout.map F
      ι := F.map sq.ι
      inl_ι := (F.map_comp _ _).symm.trans (congrArg F.map sq.inl_ι)
      inr_ι := (F.map_comp _ _).symm.trans (congrArg F.map sq.inr_ι) }
  have hLeft := leftAnodyneExtensions_cartesianPushoutProduct
    (leftAnodyneExtensions_op_of_rightAnodyne j hj) sq'
  intro X Y q hq
  exact (F.hasLiftingProperty_iff_of_isEquivalence sq.ι q).1
    (hLeft _ ((rightFibrations_iff_op_leftFibrations q).1 hq))

/-- The comparison of actual simplicial function spaces for a monomorphism and a
right fibration is a right fibration. -/
theorem rightFibrations_internalHomComparison {A B X Y : SSet.{u}}
    {i : A ⟶ B} [Mono i] {p : X ⟶ Y} (hp : rightFibrations p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) : rightFibrations sq₁₃.π := by
  rintro _ _ _ @⟨n, k, hk⟩
  let j := (horn (n + 1) k).ι
  have hj : rightAnodyneExtensions j := fun _ _ q hq ↦ hq _ (rightHornInclusions.intro k hk)
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃]
  exact rightAnodyneExtensions_cartesianPushoutProduct hj sq₁₂ _ hp

/-- The simplicial function-space comparison for a right-anodyne map and a
right fibration lifts against every simplicial monomorphism. -/
theorem rlp_monomorphisms_internalHomComparison_of_rightAnodyne {A B X Y : SSet.{u}}
    {i : A ⟶ B} (hi : rightAnodyneExtensions i) {p : X ⟶ Y} (hp : rightFibrations p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (monomorphisms SSet.{u}).rlp sq₁₃.π := by
  intro C D j hj
  let : Mono j := hj
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃]
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  exact rightAnodyneExtensions_cartesianPushoutProduct hi sq₁₂.flipTensor _ hp

end LeanFormalizations.Quasicategories
