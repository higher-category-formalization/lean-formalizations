module

public import LeanFormalizations.Quasicategories.RightFibrationFinality
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.LiftingProperties.Over

/-!
# Recognizing weak equivalences in a right-fibration model on a slice

[Cisinski 4.1.5, printed p. 138, 30 July 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=154)
specifies a model category by its cofibrations and fibrant objects and describes
fibrations between fibrant objects. Given such a model, we derive the weak
equivalences on all triangles and the finality tests of 4.1.8 and 4.1.11.
Existence of the model and comparison with the Book's particular classes are separate.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace LeanFormalizations.Quasicategories

/-- Lifting against fibrations with fibrant codomain already implies weak
equivalence. Neither object of the given arrow needs to be fibrant. -/
theorem weakEquivalence_of_lifts_fibrantTargets {D : Type u} [Category.{v} D]
    [ModelCategory D] {X Y : D} (f : X ⟶ Y)
    (h : ∀ ⦃A B : D⦄ (p : A ⟶ B), IsFibrant B → Fibration p → HasLiftingProperty f p) :
    WeakEquivalence f := by
  let J := factorizationData (trivialCofibrations D) (fibrations D) (terminal.from Y)
  let K := factorizationData (trivialCofibrations D) (fibrations D) (f ≫ J.i)
  have hz : IsFibrant J.Z := (isFibrant_iff _).2 ((fibration_iff _).2
    (terminal.hom_ext J.p (terminal.from J.Z) ▸ J.hp))
  have : HasLiftingProperty f K.p := h K.p hz ((fibration_iff _).2 K.hp)
  let a : CommSq K.i f K.p J.i := ⟨K.fac⟩
  have : HasLiftingProperty J.i K.p := hasLiftingProperty_of_wfs _ _ J.hi K.hp
  let b : CommSq a.lift J.i K.p (𝟙 J.Z) := ⟨a.fac_right.trans (Category.comp_id _).symm⟩
  -- The endomorphism fixes K.i, hence is a weak equivalence. The final
  -- fibration K.p is its retract in the arrow category.
  have fix : K.i ≫ K.p ≫ b.lift = K.i := by
    rw [← Category.assoc, K.fac, Category.assoc, b.fac_left, a.fac_left]
  have we : weakEquivalences D (K.p ≫ b.lift) :=
    (weakEquivalences D).of_precomp K.i _ K.hi.2 (fix.symm ▸ K.hi.2)
  let r : RetractArrow K.p (K.p ≫ b.lift) :=
    { i := Arrow.homMk (𝟙 K.Z) b.lift (Category.id_comp _)
      r := Arrow.homMk (𝟙 K.Z) K.p (by
        change 𝟙 _ ≫ K.p = (K.p ≫ b.lift) ≫ K.p
        rw [Category.id_comp, Category.assoc, b.fac_right, Category.comp_id])
      retract := Arrow.hom_ext _ _ (Category.id_comp _) b.fac_right }
  apply (weakEquivalence_iff _).2
  apply (weakEquivalences D).of_postcomp f J.i J.hi.2
  rw [← K.fac]
  exact (weakEquivalences D).comp_mem _ _ K.hi.2 (of_retract r we)

namespace RightFibrationCategory

open SSet SimplicialComponents

variable {S : SSet.{u}} [ModelCategory (Over S)]

/-- The three specifications of a supplied model in 4.1.5. No conditions
on its weak equivalences or on fibrations with nonfibrant target are imposed. -/
structure IsContravariantModel (S : SSet.{u}) [ModelCategory (Over S)] : Prop where
  cof : ∀ {X Y : Over S} (f : X ⟶ Y), Cofibration f ↔ Mono f
  fibrant : ∀ X : Over S, IsFibrant X ↔ rightFibrations X.hom
  fib : ∀ {X Y : Over S} (f : X ⟶ Y), IsFibrant X → IsFibrant Y →
    (Fibration f ↔ rightFibrations f.left)

namespace IsContravariantModel

variable (M : IsContravariantModel S) {X Y : Over S}

include M

/-- Right-anodyne triangles are weak equivalences even with arbitrary target. -/
theorem rightAnodyne_le : sliceRightAnodyne S ≤ weakEquivalences (Over S) := by
  intro A B i hi
  apply (weakEquivalence_iff i).1
  apply weakEquivalence_of_lifts_fibrantTargets
  intro U V p hV hp
  have : IsFibrant V := hV
  have : Fibration p := hp
  have : HasLiftingProperty i.left p.left :=
    (show rightAnodyneExtensions i.left from hi) p.left
      ((M.fib p (isFibrant_of_fibration p) hV).1 hp)
  exact HasLiftingProperty.over i p

/-- A trivial fibration in the slice lifts against all underlying monos,
including those given without a structure map to the base. -/
theorem trivialFibration_iff (p : X ⟶ Y) :
    trivialFibrations (Over S) p ↔ (monomorphisms SSet.{u}).rlp p.left := by
  rw [← cofibrations_rlp]
  constructor
  · intro hp A B i hi
    have : Mono i := hi
    refine ⟨fun {f g} sq ↦ ?_⟩
    let j := finalityTriangle i (g ≫ Y.hom)
    let a : Over.mk (i ≫ g ≫ Y.hom) ⟶ X := Over.homMk f (by
      change f ≫ X.hom = i ≫ g ≫ Y.hom
      rw [← p.w, ← Category.assoc, sq.w, Category.assoc])
    let b : Over.mk (g ≫ Y.hom) ⟶ Y := Over.homMk g rfl
    have : Mono j.left := ‹Mono i›
    have : HasLiftingProperty j p :=
      hp j ((cofibration_iff j).1 ((M.cof j).2 (Over.mono_of_mono_left j)))
    let t : CommSq a j p b := ⟨Over.OverMorphism.ext sq.w⟩
    exact CommSq.HasLift.mk' ⟨t.lift.left, congrArg Over.Hom.left t.fac_left,
      congrArg Over.Hom.left t.fac_right⟩
  · intro hp A B i hi
    have : Mono i := (M.cof i).1 ((cofibration_iff i).2 hi)
    have : HasLiftingProperty i.left p.left := hp _ (monomorphisms.infer_property _)
    exact HasLiftingProperty.over i p

/-- The single-target form of Cisinski 4.1.11. The target structure map is
a right fibration and the source of the triangle is unrestricted. -/
theorem weakEquivalence_iff_isRightCofinal (f : X ⟶ Y) (hY : rightFibrations Y.hom) :
    WeakEquivalence f ↔ IsRightCofinal f.left := by
  let F := factorizationData rightAnodyneExtensions rightFibrations f.left
  let Z := Over.mk (F.p ≫ Y.hom)
  let i : X ⟶ Z := Over.homMk F.i (by
    change F.i ≫ F.p ≫ Y.hom = X.hom
    rw [← Category.assoc, F.fac, f.w])
  let p : Z ⟶ Y := Over.homMk F.p rfl
  have hi : weakEquivalences (Over S) i := M.rightAnodyne_le i F.hi
  have hp : Fibration p :=
    (M.fib p ((M.fibrant Z).2 (rightFibrations.comp_mem _ _ F.hp hY))
      ((M.fibrant Y).2 hY)).2 F.hp
  rw [isRightCofinal_iff_rlp_rightFactor f.left F, weakEquivalence_iff]
  conv_lhs => rw [← show i ≫ p = f from Over.OverMorphism.ext F.fac]
  have e : weakEquivalences (Over S) p ↔ (monomorphisms SSet.{u}).rlp F.p :=
    (weakEquivalence_iff p).symm.trans
      ((and_iff_right hp).symm.trans ((mem_trivialFibrations_iff p).symm.trans
        (M.trivialFibration_iff p)))
  exact (Iff.intro ((weakEquivalences _).of_precomp i p hi)
    ((weakEquivalences _).comp_mem i p hi)).trans e

/-- For an arbitrary target, replace only that target by a right fibration.
This identifies the weak equivalences on the entire slice. -/
theorem weakEquivalence_iff_isIso (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsIso ((sliceComponents S).map f) := by
  let j := (rightReplacementUnit S).app Y
  have hj := rightAnodyne_rightReplacementUnit S Y
  have wj := M.rightAnodyne_le j hj
  have : IsIso ((sliceComponents S).map j) := isIso_sliceComponents_map_of_rightAnodyne j hj
  have e : WeakEquivalence f ↔ WeakEquivalence (f ≫ j) := by
    rw [weakEquivalence_iff, weakEquivalence_iff]
    exact ⟨fun h ↦ (weakEquivalences _).comp_mem _ _ h wj, fun h ↦
      (weakEquivalences _).of_postcomp _ _ wj h⟩
  have hr := ((rightReplacement S).obj Y).property
  refine e.trans ((M.weakEquivalence_iff_isRightCofinal (f ≫ j) hr).trans
    ((isIso_sliceComponents_map_iff_isRightCofinal (f ≫ j) hr).symm.trans ?_))
  rw [Functor.map_comp, isIso_comp_right_iff]

/-- The supplied model has the component category of right fibrations as
an ordinary localization. -/
theorem isLocalization :
    (sliceComponents S).IsLocalization (weakEquivalences (Over S)) :=
  sliceComponents_isLocalization_of_le _ M.rightAnodyne_le fun _ _ f h ↦
    (M.weakEquivalence_iff_isIso f).1 ((weakEquivalence_iff f).2 h)

/-- Between right fibrations the model equivalences are precisely the
homotopy equivalences on the strict vertex fibers. -/
theorem weakEquivalence_iff_pointwise {U V : RightFibrationCategory S} (f : U ⟶ V) :
    WeakEquivalence f.hom ↔ pointwiseEquivalences S f := by
  let e := projectionIsoSliceComponents S
  have : IsIso (e.hom.app U) := (e.app U).isIso_hom
  have : IsIso (e.hom.app V) := (e.app V).isIso_hom
  refine (M.weakEquivalence_iff_isIso f.hom).trans
    (Iff.trans ?_ (pointwiseEquivalences_iff_isIso_projection_map f).symm)
  exact (isIso_comp_left_iff (e.hom.app U) ((sliceInclusion S ⋙ sliceComponents S).map f)).symm.trans
    ((iff_of_eq (congrArg IsIso (e.hom.naturality f).symm)).trans
      (isIso_comp_right_iff _ (e.hom.app V)))

/-- All three classes are determined. In particular this characterizes
fibrations with arbitrary, possibly nonfibrant, target. -/
theorem classes :
    let W := (isomorphisms _).inverseImage (sliceComponents S)
    cofibrations (Over S) = monomorphisms (Over S) ∧
      weakEquivalences (Over S) = W ∧
      fibrations (Over S) = (monomorphisms (Over S) ⊓ W).rlp := by
  intro W
  have hc : cofibrations (Over S) = monomorphisms (Over S) := by
    funext X Y f
    exact propext ((cofibration_iff f).symm.trans (M.cof f))
  have hw : weakEquivalences (Over S) = W := by
    funext X Y f
    exact propext ((weakEquivalence_iff f).symm.trans (M.weakEquivalence_iff_isIso f))
  refine ⟨hc, hw, ?_⟩
  rw [← hc, ← hw]
  exact (rlp_eq_of_wfs (trivialCofibrations _) (fibrations _)).symm

end IsContravariantModel

section

variable [∀ T : SSet.{u}, ModelCategory (Over T)]
    (models : ∀ T : SSet.{u}, IsContravariantModel T)
    {A B C : SSet.{u}}

include models

/-- The universal weak-equivalence test of 4.1.8 agrees with the section-space
test. Quantification is over every simplicial set in the given universe. -/
theorem isRightCofinal_iff_forall_weakEquivalence (f : A ⟶ B) :
    IsRightCofinal f ↔ ∀ (T : SSet.{u}) (p : B ⟶ T),
      WeakEquivalence (finalityTriangle f p) :=
  (isRightCofinal_iff_forall_sliceComponents f).trans (forall_congr' fun T ↦
    forall_congr' fun p ↦ ((models T).weakEquivalence_iff_isIso (finalityTriangle f p)).symm)

/-- Cisinski 4.1.11 for the supplied models, with both sides expressed in
their weak equivalences. No section-space or pointwise premise is needed. -/
theorem forall_weakEquivalence_iff_of_rightFibration
    (f : A ⟶ B) (p : B ⟶ C) (hp : rightFibrations p) :
    (∀ (T : SSet.{u}) (q : B ⟶ T), WeakEquivalence (finalityTriangle f q)) ↔
      WeakEquivalence (finalityTriangle f p) :=
  (isRightCofinal_iff_forall_weakEquivalence models f).symm.trans
    ((models C).weakEquivalence_iff_isRightCofinal (finalityTriangle f p) hp).symm

end

end RightFibrationCategory
end LeanFormalizations.Quasicategories
