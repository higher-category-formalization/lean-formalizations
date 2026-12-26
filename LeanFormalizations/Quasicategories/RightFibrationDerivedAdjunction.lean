module

public import LeanFormalizations.Quasicategories.RightFibrationDerivedPullback
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import all LeanFormalizations.Quasicategories.RightFibrationDerivedPullback

/-!
# Derived slice adjunction on right-fibration components

The inverse mate of the derived pullback comparison is invertible at every
slice object. This makes component pushforward an absolute left derived
functor. The adjunction obtained by deriving the slice adjunction is the given
component adjunction, with the same unit and counit.

This is an ordinary derived comparison toward Cisinski 4.4.8. Identification
with the Book model and comparison of its base-change squares remain separate.
-/

public section

open CategoryTheory MorphismProperty SSet
open CategoryTheory.Functor

universe u v w

namespace LeanFormalizations.Quasicategories.RightFibrationCategory

open SimplicialComponents

noncomputable section

variable {A B : SSet.{u}} (p : A ⟶ B)

/-- The inverse mate from component pushforward to localized postcomposition. -/
@[expose] def pushforwardComparison :
    sliceComponents A ⋙ pushforwardComponents p ⟶ Over.map p ⋙ sliceComponents B :=
  (mateEquiv (Over.mapPullbackAdj p) (pushforwardComponentsAdjunction p)).symm
    (pullbackComparison p)

/-- The composite replacement unit for a slice object and then its postcomposition. -/
@[expose] def postcompositionUnit (X : Over A) :
    (Over.map p).obj X ⟶ (pushforwardObject p ((rightReplacement A).obj X)).obj :=
  (Over.map p).map ((rightReplacementUnit A).app X) ≫
    pushforwardUnit p ((rightReplacement A).obj X)

theorem rightAnodyne_postcompositionUnit (X : Over A) :
    rightAnodyneExtensions (postcompositionUnit p X).left :=
  rightFibrations.llp.comp_mem _ _ (rightAnodyne_rightReplacementUnit A X)
    (rightAnodyne_pushforwardUnit p ((rightReplacement A).obj X))

/-- The replacement of the strict postcomposition extends along the composite unit. -/
theorem exists_postcompositionExtension (X : Over A) :
    ∃ c : pushforwardObject p ((rightReplacement A).obj X) ⟶
        (rightReplacement B).obj ((Over.map p).obj X),
      postcompositionUnit p X ≫ c.hom = (rightReplacementUnit B).app ((Over.map p).obj X) := by
  let Y := pushforwardObject p ((rightReplacement A).obj X)
  let Z := (rightReplacement B).obj ((Over.map p).obj X)
  let i := postcompositionUnit p X
  let j := (rightReplacementUnit B).app ((Over.map p).obj X)
  have sq : CommSq j.left i.left Z.obj.hom Y.obj.hom := ⟨j.w.trans i.w.symm⟩
  obtain ⟨l⟩ := ((rightAnodyne_postcompositionUnit p X _ Z.property).sq_hasLift sq).exists_lift
  exact ⟨⟨Over.homMk l.l l.fac_right⟩, Over.OverMorphism.ext l.fac_left⟩

/-- Compatibility of the component and strict units at every slice object. -/
theorem pushforwardComparison_unit (X : Over A) :
    (pushforwardComponentsAdjunction p).unit.app ((sliceComponents A).obj X) ≫
        (componentFunctor (pullbackFunctor p)).map ((pushforwardComparison p).app X) =
      (sliceComponents A).map ((Over.mapPullbackAdj p).unit.app X) ≫
        (pullbackComparison p).app ((Over.map p).obj X) :=
  (unit_mateEquiv_symm (Over.mapPullbackAdj p) (pushforwardComponentsAdjunction p)
    (pullbackComparison p) X).symm

/-- Compatibility of the component and strict counits at every slice object. -/
theorem pushforwardComparison_counit (Y : Over B) :
    (pushforwardComponents p).map ((pullbackComparison p).app Y) ≫
        (pushforwardComponentsAdjunction p).counit.app ((sliceComponents B).obj Y) =
      (pushforwardComparison p).app ((Over.pullback p).obj Y) ≫
        (sliceComponents B).map ((Over.mapPullbackAdj p).counit.app Y) :=
  mateEquiv_counit_symm (Over.mapPullbackAdj p) (pushforwardComponentsAdjunction p)
    (pullbackComparison p) Y

variable (X : Over A)
    (c : pushforwardObject p ((rightReplacement A).obj X) ⟶
      (rightReplacement B).obj ((Over.map p).obj X))
    (hc : postcompositionUnit p X ≫ c.hom = (rightReplacementUnit B).app ((Over.map p).obj X))

include hc in
private theorem transpose_extension :
    (rightReplacementUnit A).app X ≫
        (pushforwardTranspose p (F := (rightReplacement A).obj X)
          (Y := (rightReplacement B).obj ((Over.map p).obj X))
          (pushforwardUnit p ((rightReplacement A).obj X) ≫ c.hom)).hom =
      (Over.mapPullbackAdj p).unit.app X ≫
        (Over.pullback p).map ((rightReplacementUnit B).app ((Over.map p).obj X)) := by
  change _ ≫ (Over.mapPullbackAdj p).homEquiv _ _ _ = _
  erw [← Adjunction.homEquiv_naturality_left, ← Category.assoc, hc,
    Adjunction.homEquiv_unit]
  rfl

include hc in
/-- Every strict extension represents the inverse mate, on arbitrary slice objects. -/
theorem pushforwardComparison_app :
    (pushforwardComparison p).app X = (projection (RightFibrationCategory B)).map c := by
  let R := (rightReplacement A).obj X
  let Y := (rightReplacement B).obj ((Over.map p).obj X)
  let u := (Over.mapPullbackAdj p).unit.app X
  apply ((pushforwardComponentsAdjunction p).homEquiv
    ((projection _).obj R) ((projection _).obj Y)).injective
  erw [pushforwardComponentsAdjunction_homEquiv p (F := R) Y c,
    Adjunction.homEquiv_unit, pushforwardComparison_unit]
  obtain ⟨d, hd⟩ := exists_pullbackComparison p ((Over.map p).obj X)
  erw [pullbackComparison_app p _ d hd]
  change (projection (RightFibrationCategory A)).map ((rightReplacement A).map u) ≫
    (projection (RightFibrationCategory A)).map d = _
  erw [← Functor.map_comp]
  apply projection_ext
  change (rightReplacementUnit A).app X ≫ ((rightReplacement A).map u).hom ≫ d.hom = _
  erw [← Category.assoc, ← unit_naturality, Category.assoc, hd]
  exact (transpose_extension p X c hc).symm

/-- Localized postcomposition agrees naturally with pushforward on components.
No hypothesis is needed on the map of bases or on the objects being pushed forward. -/
theorem isIso_pushforwardComparison : IsIso (pushforwardComparison p) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro E
  obtain ⟨f, hf⟩ := exists_postcompositionExtension p E
  rw [pushforwardComparison_app p E f hf]
  apply isIso_projection_comparison _ (rightAnodyne_postcompositionUnit p E) f
  erw [hf]
  exact rightAnodyne_rightReplacementUnit B _

variable (W : MorphismProperty (Over A)) [(sliceComponents A).IsLocalization W]

/-- The component pushforward is the total left derived functor of postcomposition
followed by localization. -/
theorem pushforwardComponents_isLeftDerivedFunctor :
    (pushforwardComponents p).IsLeftDerivedFunctor (pushforwardComparison p) W := by
  have := isIso_pushforwardComparison p
  exact Functor.isLeftDerivedFunctor_of_inverts W _ (asIso (pushforwardComparison p))

/-- The left derived functor remains derived after arbitrary postcomposition. -/
theorem pushforwardComponents_isLeftDerivedFunctor_whisker {D : Type v} [Category.{w} D]
    (K : ComponentCategory (RightFibrationCategory B) ⥤ D) :
    (pushforwardComponents p ⋙ K).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight (pushforwardComparison p) K) W := by
  have := isIso_pushforwardComparison p
  exact Functor.isLeftDerivedFunctor_of_inverts W _
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (asIso (pushforwardComparison p)) K)

variable (V : MorphismProperty (Over B)) [(sliceComponents B).IsLocalization V]

/-- Derive the strict adjunction using the two actual comparisons and Mathlib's
universal constructions. -/
@[expose] def derivedSliceAdjunction :
    pushforwardComponents p ⊣ componentFunctor (pullbackFunctor p) := by
  letI := pushforwardComponents_isLeftDerivedFunctor p W
  letI := pullbackComponents_isRightDerivedFunctor p V
  letI := pushforwardComponents_isLeftDerivedFunctor_whisker p W
    (componentFunctor (pullbackFunctor p))
  letI : (componentFunctor (pullbackFunctor p) ⋙ pushforwardComponents p).IsRightDerivedFunctor
      (Functor.whiskerRight (pullbackComparison p) (pushforwardComponents p) ≫
        (Functor.associator _ _ _).hom) V :=
    ⟨pullbackComponents_isLeftKanExtension_whisker p (pushforwardComponents p)⟩
  exact (Over.mapPullbackAdj p).derived W V (pushforwardComparison p) (pullbackComparison p)

/-- The derived adjunction is precisely the existing component adjunction,
including its unit and counit. -/
theorem derivedSliceAdjunction_eq :
    derivedSliceAdjunction p W V = pushforwardComponentsAdjunction p := by
  have := isIso_pushforwardComparison p
  have := pushforwardComponents_isLeftDerivedFunctor_whisker p W
    (componentFunctor (pullbackFunctor p))
  apply Adjunction.ext
  apply Localization.natTrans_ext (sliceComponents A) W
  intro E
  apply (cancel_mono ((componentFunctor (pullbackFunctor p)).map
    ((pushforwardComparison p).app E))).1
  exact ((Over.mapPullbackAdj p).derivedη_fac_app W
    (pushforwardComparison p) (pullbackComparison p) E).trans
      (pushforwardComparison_unit p E).symm

/-- In particular the original slice adjunction derives to the component
adjunction at right-anodyne maps on both slices. -/
theorem derivedSliceAdjunction_rightAnodyne :
    letI := sliceComponents_isLocalization A
    letI := sliceComponents_isLocalization B
    derivedSliceAdjunction p (sliceRightAnodyne A) (sliceRightAnodyne B) =
      pushforwardComponentsAdjunction p := by
  let := sliceComponents_isLocalization A
  let := sliceComponents_isLocalization B
  exact derivedSliceAdjunction_eq p _ _

end

end LeanFormalizations.Quasicategories.RightFibrationCategory
