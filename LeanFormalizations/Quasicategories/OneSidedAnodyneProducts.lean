module

public import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
public import LeanFormalizations.Quasicategories.CofinalComposition
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Products of one-sided anodyne and cofinal maps

The pushout-product with an initial inclusion computes ordinary whiskering
(Cisinski, Proposition 3.4.3). For the trivial-fibration factor, the product
square is a pullback. Together these give the product test for cofinal maps
in HTT Corollary 4.1.1.13 (April 2017, p. 228), using the shared section-space
predicate, without a quasicategory assumption.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty

universe u v w

namespace LeanFormalizations.Quasicategories

section Cartesian

variable {C : Type v} [Category.{w} C] [CartesianMonoidalCategory C]

/-- `K × g` is the base change of `g` along the second product projection. -/
theorem isPullback_whiskerLeft_snd {Y Z : C} (g : Y ⟶ Z) (K : C) :
    IsPullback (snd K Y) (K ◁ g) g (snd K Z) := by
  have h : snd K Y ≫ g = (K ◁ g) ≫ snd K Z := by simp
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ h)
  refine PullbackCone.IsLimit.mk h (fun s ↦ lift (s.snd ≫ fst K Z) s.fst) ?_ ?_ ?_
  · intro s; simp
  · intro s
    apply CartesianMonoidalCategory.hom_ext <;> simp [s.condition]
  · intro s m h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simpa using congrArg (· ≫ fst K Z) h₂
    · simpa using h₁

/-- Right lifting against `i` is preserved by taking the product with any object on the left. -/
theorem hasLiftingProperty_whiskerLeft {A B Y Z : C} (i : A ⟶ B) (g : Y ⟶ Z)
    [HasLiftingProperty i g] (K : C) : HasLiftingProperty i (K ◁ g) :=
  (isPullback_whiskerLeft_snd g K).hasLiftingProperty i

end Cartesian

variable {A B : SSet.{u}} {i : A ⟶ B}

/-- The product with an arbitrary simplicial set preserves left-anodyne maps. -/
theorem leftAnodyneExtensions.whiskerLeft (hi : leftAnodyneExtensions i) (K : SSet.{u}) :
    leftAnodyneExtensions (K ◁ i) :=
  leftAnodyneExtensions_cartesianPushoutProduct hi
    (.ofIsInitialLeft (curriedTensor _) (initial.to K) i initialIsInitial)

/-- A left-anodyne map remains left anodyne with the fixed factor on the right. -/
theorem leftAnodyneExtensions.whiskerRight (hi : leftAnodyneExtensions i) (K : SSet.{u}) :
    leftAnodyneExtensions (i ▷ K) := by
  let e : Arrow.mk (K ◁ i) ≅ Arrow.mk (i ▷ K) := Arrow.isoMk (β_ K A) (β_ K B)
  exact (leftFibrations.llp.arrow_mk_iso_iff e).1 (leftAnodyneExtensions.whiskerLeft hi K)

/-- The product with an arbitrary simplicial set preserves right-anodyne maps. -/
theorem rightAnodyneExtensions.whiskerLeft (hi : rightAnodyneExtensions i) (K : SSet.{u}) :
    rightAnodyneExtensions (K ◁ i) :=
  rightAnodyneExtensions_cartesianPushoutProduct hi
    (.ofIsInitialLeft (curriedTensor _) (initial.to K) i initialIsInitial)

/-- A right-anodyne map remains right anodyne with the fixed factor on the right. -/
theorem rightAnodyneExtensions.whiskerRight (hi : rightAnodyneExtensions i) (K : SSet.{u}) :
    rightAnodyneExtensions (i ▷ K) := by
  let e : Arrow.mk (K ◁ i) ≅ Arrow.mk (i ▷ K) := Arrow.isoMk (β_ K A) (β_ K B)
  exact (rightFibrations.llp.arrow_mk_iso_iff e).1 (rightAnodyneExtensions.whiskerLeft hi K)

/-- HTT Corollary 4.1.1.13: `K × A ⟶ K × B` is cofinal for every cofinal `A ⟶ B`. -/
theorem IsRightCofinal.whiskerLeft (hi : IsRightCofinal i) (K : SSet.{u}) :
    IsRightCofinal (K ◁ i) := by
  let F := factorizationData rightAnodyneExtensions rightFibrations i
  have hp := (isRightCofinal_iff_rlp_rightFactor i F).1 hi
  rw [← F.fac, whiskerLeft_comp]
  refine (isRightCofinal_of_rightAnodyne (rightAnodyneExtensions.whiskerLeft F.hi K)).comp
    (isRightCofinal_of_rlp_monomorphisms ?_)
  exact (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_whiskerLeft_snd F.p K) hp

end LeanFormalizations.Quasicategories
