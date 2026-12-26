module

public import LeanFormalizations.Quasicategories.RightFibrationDerivedAdjunction
public import LeanFormalizations.Quasicategories.RightFibrationProperBaseChange

/-!
# The descended postcomposition square on right-fibration components

Conjugating the localization of the strict postcomposition square gives exactly
the square of iterated restrictions. This compares the maps for every commuting
square, before imposing the hypotheses that make the base-change mate invertible.
The target is Cisinski (4.4.8.5), in the ordinary component localization.
For the downstream mathematical specification see ochachacha, HTT Book #899,
HigherToposTheory/Chapter4/SmoothDerivedBaseChange.lean, at
49aa15618acb953ee3f1f2df92f300e5260f7d8f, lines 89–120. Here we construct the
isomorphisms objectwise and use them as localization lifting data.
-/

public section

open CategoryTheory Limits SSet
open CategoryTheory.Functor

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory

open SimplicialComponents

noncomputable section

variable {A' A B' B : SSet.{u}} {q : A' ⟶ B'} {a : A' ⟶ A} {p : A ⟶ B} {b : B' ⟶ B}
    (w : a ≫ p = q ≫ b)

-- Separate the categorical pasting from the slice computations. This keeps
-- elaboration from expanding the chosen replacements and both adjunctions.
private theorem paste {C : Type*} [Category* C] {U V W X Y Z : C}
    {f : U ⟶ V} {g : V ⟶ W} {h : U ⟶ X} {i : X ⟶ W}
    {j : W ⟶ Z} {k : X ⟶ Y} {l : Y ⟶ Z}
    (left : f ≫ g = h ≫ i) (right : i ≫ j = k ≫ l) :
    f ≫ g ≫ j = (h ≫ k) ≫ l := by
  rw [← Category.assoc, left, Category.assoc, right, Category.assoc]

private theorem mapped_square {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Z T : C} {f : X ⟶ Y} {g : Y ⟶ T} {h : X ⟶ Z} {i : Z ⟶ T}
    (e : f ≫ g = h ≫ i) : F.map f ≫ F.map g = F.map h ≫ F.map i := by
  rw [← F.map_comp, e, F.map_comp]

private def strictSquareIso :
    Over.map q ⋙ Over.map b ≅ Over.map a ⋙ Over.map p :=
  NatIso.ofComponents (fun X ↦ Over.isoMk (Iso.refl X.left) (by
    change 𝟙 X.left ≫ (X.hom ≫ a) ≫ p = (X.hom ≫ q) ≫ b
    rw [Category.id_comp, Category.assoc, Category.assoc, w])) (by
      intro X Y f
      apply Over.OverMorphism.ext
      change f.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ f.left
      rw [Category.comp_id, Category.id_comp])

private def pairComparison (a : A' ⟶ A) (p : A ⟶ B) :
    sliceComponents A' ⋙ (pushforwardComponents a ⋙ pushforwardComponents p) ≅
      (Over.map a ⋙ Over.map p) ⋙ sliceComponents B := by
  letI := isIso_pushforwardComparison a
  letI := isIso_pushforwardComparison p
  refine NatIso.ofComponents (fun X ↦
    (pushforwardComponents p).mapIso ((asIso (pushforwardComparison a)).app X) ≪≫
      (asIso (pushforwardComparison p)).app ((Over.map a).obj X)) ?_
  intro X Y f
  exact paste (mapped_square (pushforwardComponents p) ((pushforwardComparison a).naturality f))
    ((pushforwardComparison p).naturality ((Over.map a).map f))

@[instance_reducible] private def pairLifting (a : A' ⟶ A) (p : A ⟶ B) :
    Localization.Lifting (sliceComponents A') (sliceRightAnodyne A')
      ((Over.map a ⋙ Over.map p) ⋙ sliceComponents B)
      (pushforwardComponents a ⋙ pushforwardComponents p) :=
  ⟨pairComparison a p⟩

attribute [local instance] sliceComponents_isLocalization

/-- Descent of the strict postcomposition square using the derived comparisons. -/
def pushforwardComponentsSquare :
    pushforwardComponents q ⋙ pushforwardComponents b ≅
      pushforwardComponents a ⋙ pushforwardComponents p :=
  letI := pairLifting q b
  letI := pairLifting a p
  Localization.liftNatIso (sliceComponents A') (sliceRightAnodyne A')
    _ _ (pushforwardComponents q ⋙ pushforwardComponents b)
    (pushforwardComponents a ⋙ pushforwardComponents p)
    (isoWhiskerRight (strictSquareIso w) (sliceComponents B))

/-- The inverse mate obtained by descending postcomposition and conjugating. -/
def derivedComponentBaseChange :
    componentFunctor (pullbackFunctor a) ⋙ pushforwardComponents q ⟶
      pushforwardComponents p ⋙ componentFunctor (pullbackFunctor b) :=
  (mateEquiv (pushforwardComponentsAdjunction p) (pushforwardComponentsAdjunction q)).symm
    (conjugateIsoEquiv
      ((pushforwardComponentsAdjunction a).comp (pushforwardComponentsAdjunction p))
      ((pushforwardComponentsAdjunction q).comp (pushforwardComponentsAdjunction b))
      (pushforwardComponentsSquare w)).hom

private theorem restrict_unit (p : A ⟶ B) (Y : RightFibrationCategory B) :
    (projectionIsoSliceComponents A).hom.app ((pullbackOrdinary p).obj Y) ≫
        (pullbackComparison p).app Y.obj =
      (componentFunctor (pullbackFunctor p)).map ((projectionIsoSliceComponents B).hom.app Y) := by
  obtain ⟨c, hc⟩ := exists_pullbackComparison p Y.obj
  erw [pullbackComparison_app p _ c hc, projectionIsoSliceComponents_hom_app,
    projectionIsoSliceComponents_hom_app, pullbackComponents_map_projection, ← Functor.map_comp]
  exact congrArg (projection _).map (InducedCategory.hom_ext hc)

private theorem counit_projection (p : A ⟶ B) (Y : RightFibrationCategory B) :
    (pushforwardComponentsAdjunction p).counit.app ((projection _).obj Y) ≫
        (projectionIsoSliceComponents B).hom.app Y =
      (pushforwardComponents p).map
        ((projectionIsoSliceComponents A).hom.app ((pullbackOrdinary p).obj Y)) ≫
        (pushforwardComparison p).app ((Over.pullback p).obj Y.obj) ≫
        (sliceComponents B).map ((Over.mapPullbackAdj p).counit.app Y.obj) := by
  refine ((pushforwardComponentsAdjunction p).counit.naturality
    ((projectionIsoSliceComponents B).hom.app Y)).symm.trans ?_
  refine (congrArg (fun f ↦ (pushforwardComponents p).map f ≫
    (pushforwardComponentsAdjunction p).counit.app ((sliceComponents B).obj Y.obj))
    (restrict_unit p Y).symm).trans ?_
  erw [Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (pushforwardComparison_counit p Y.obj)

-- The first projection computes the composite counit. The other projection
-- is fixed by the equation over A' in the slice.
private theorem strict_counit (Y : RightFibrationCategory B) :
    (Over.map q ⋙ Over.map b).map (restrictionSquareIso w Y).hom.hom ≫
        ((Over.mapPullbackAdj q).comp (Over.mapPullbackAdj b)).counit.app Y.obj =
      (strictSquareIso w).hom.app ((Over.pullback a).obj ((Over.pullback p).obj Y.obj)) ≫
        ((Over.mapPullbackAdj a).comp (Over.mapPullbackAdj p)).counit.app Y.obj := by
  apply Over.OverMorphism.ext
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app]
  change _ = 𝟙 _ ≫ _
  erw [Category.id_comp]
  exact restrictionSquareIso_fst w Y

private theorem pairComparison_app (a : A' ⟶ A) (p : A ⟶ B) (X : Over A') :
    (pairComparison a p).hom.app X =
      (pushforwardComponents p).map ((pushforwardComparison a).app X) ≫
        (pushforwardComparison p).app ((Over.map a).obj X) := by
  rfl

private theorem slide {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {W X Y Z : C} {U V T : D} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (i : F.obj Z ⟶ V)
    (j : F.obj Y ⟶ U) (k : U ⟶ V) (l : V ⟶ T) (e : F.map h ≫ i = j ≫ k) :
    F.map (f ≫ g ≫ h) ≫ i ≫ l = F.map f ≫ (F.map g ≫ j) ≫ k ≫ l := by
  rw [map_comp, map_comp, Category.assoc, Category.assoc, ← Category.assoc _ i, e,
    Category.assoc, Category.assoc]

private theorem pair_counit (a : A' ⟶ A) (p : A ⟶ B) (Y : RightFibrationCategory B) :
    ((pushforwardComponentsAdjunction a).comp (pushforwardComponentsAdjunction p)).counit.app
        ((projection _).obj Y) ≫ (projectionIsoSliceComponents B).hom.app Y =
      (pushforwardComponents a ⋙ pushforwardComponents p).map
        ((projectionIsoSliceComponents A').hom.app
          ((pullbackOrdinary a).obj ((pullbackOrdinary p).obj Y))) ≫
      (pairComparison a p).hom.app ((Over.pullback a).obj ((Over.pullback p).obj Y.obj)) ≫
      (sliceComponents B).map
        (((Over.mapPullbackAdj a).comp (Over.mapPullbackAdj p)).counit.app Y.obj) := by
  have h := (pushforwardComparison p).naturality
    ((Over.mapPullbackAdj a).counit.app ((Over.pullback p).obj Y.obj))
  simp only [Functor.comp_map] at h
  rw [Adjunction.comp_counit_app, Category.assoc]
  erw [counit_projection p Y, ← Category.assoc, ← Functor.map_comp,
    counit_projection a ((pullbackOrdinary p).obj Y)]
  rw [pairComparison_app, Adjunction.comp_counit_app, Functor.comp_map]
  rw [(sliceComponents B).map_comp]
  exact slide (pushforwardComponents p) _ _ _ _ _ _ _ h

private theorem square_fac (X : Over A') :
    (pushforwardComponentsSquare w).hom.app ((sliceComponents A').obj X) ≫
        (pairComparison a p).hom.app X =
      (pairComparison q b).hom.app X ≫ (sliceComponents B).map ((strictSquareIso w).hom.app X) := by
  unfold pushforwardComponentsSquare Localization.liftNatIso
  dsimp only
  rw [Localization.liftNatTrans_app]
  change ((pairComparison q b).hom.app X ≫
    (sliceComponents B).map ((strictSquareIso w).hom.app X) ≫
      (pairComparison a p).inv.app X) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

-- Compare the two pushforwards directly on a strict right fibration.
private def projectedPair (a : A' ⟶ A) (p : A ⟶ B) (X : RightFibrationCategory A') :
    (pushforwardComponents a ⋙ pushforwardComponents p).obj ((projection _).obj X) ⟶
      (sliceComponents B).obj ((Over.map a ⋙ Over.map p).obj X.obj) :=
  (pushforwardComponents a ⋙ pushforwardComponents p).map
    ((projectionIsoSliceComponents A').hom.app X) ≫ (pairComparison a p).hom.app X.obj

private theorem projectedPair_naturality (a : A' ⟶ A) (p : A ⟶ B)
    {X Y : RightFibrationCategory A'} (f : X ⟶ Y) :
    (pushforwardComponents a ⋙ pushforwardComponents p).map ((projection _).map f) ≫
      projectedPair a p Y = projectedPair a p X ≫
        (sliceComponents B).map ((Over.map a ⋙ Over.map p).map f.hom) := by
  exact paste (mapped_square (pushforwardComponents a ⋙ pushforwardComponents p)
    ((projectionIsoSliceComponents A').hom.naturality f))
    ((pairComparison a p).hom.naturality f.hom)

private theorem projectedPair_square (X : RightFibrationCategory A') :
    (pushforwardComponentsSquare w).hom.app ((projection _).obj X) ≫ projectedPair a p X =
      projectedPair q b X ≫ (sliceComponents B).map ((strictSquareIso w).hom.app X.obj) := by
  exact paste ((pushforwardComponentsSquare w).hom.naturality
    ((projectionIsoSliceComponents A').hom.app X)).symm (square_fac w X.obj)

private theorem projectedPair_counit (a : A' ⟶ A) (p : A ⟶ B) (Y : RightFibrationCategory B) :
    ((pushforwardComponentsAdjunction a).comp (pushforwardComponentsAdjunction p)).counit.app
        ((projection _).obj Y) ≫ (projectionIsoSliceComponents B).hom.app Y =
      projectedPair a p ((pullbackOrdinary a).obj ((pullbackOrdinary p).obj Y)) ≫
        (sliceComponents B).map
          (((Over.mapPullbackAdj a).comp (Over.mapPullbackAdj p)).counit.app Y.obj) :=
  (pair_counit a p Y).trans (Category.assoc _ _ _).symm

private theorem compare_counits {C : Type*} [Category* C] {U V W X Y Y' Z T : C}
    {f : U ⟶ V} {g : U ⟶ W} {i : V ⟶ T} {j : W ⟶ T} {δ : T ⟶ Z} [Mono δ]
    {s : U ⟶ X} {v : V ⟶ Y} {w : W ⟶ Y'} {r : X ⟶ Y} {t : X ⟶ Y'} {e : Y ⟶ Z} {d : Y' ⟶ Z}
    (c₁ : i ≫ δ = v ≫ e) (c₂ : j ≫ δ = w ≫ d)
    (n₁ : f ≫ v = s ≫ r) (n₂ : g ≫ w = s ≫ t) (sq : r ≫ e = t ≫ d) :
    f ≫ i = g ≫ j := by
  apply (cancel_mono δ).1
  rw [Category.assoc, Category.assoc, c₁, c₂, ← Category.assoc, n₁, Category.assoc,
    sq, ← Category.assoc, ← n₂, Category.assoc]

-- Cancel the projected replacement unit of Y after comparing both paths
-- with the localization of the strict counit identity.
private theorem counit_square (Y : RightFibrationCategory B) :
    (pushforwardComponents q ⋙ pushforwardComponents b).map
        ((projection _).map (restrictionSquareIso w Y).hom) ≫
        ((pushforwardComponentsAdjunction q).comp (pushforwardComponentsAdjunction b)).counit.app
          ((projection _).obj Y) =
      (pushforwardComponentsSquare w).hom.app
        ((projection _).obj ((pullbackOrdinary a).obj ((pullbackOrdinary p).obj Y))) ≫
        ((pushforwardComponentsAdjunction a).comp (pushforwardComponentsAdjunction p)).counit.app
          ((projection _).obj Y) := by
  exact compare_counits (projectedPair_counit q b Y) (projectedPair_counit a p Y)
    (projectedPair_naturality q b (restrictionSquareIso w Y).hom)
    (projectedPair_square w ((pullbackOrdinary a).obj ((pullbackOrdinary p).obj Y)))
    (mapped_square (sliceComponents B) (strict_counit w Y))

/-- Conjugation recovers the iterated pullback comparison, including its direction. -/
theorem conjugate_pushforwardComponentsSquare :
    conjugateIsoEquiv
      ((pushforwardComponentsAdjunction a).comp (pushforwardComponentsAdjunction p))
      ((pushforwardComponentsAdjunction q).comp (pushforwardComponentsAdjunction b))
      (pushforwardComponentsSquare w) = restrictionComponentsSquare w := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  let Y : RightFibrationCategory B := X
  let L := (pushforwardComponentsAdjunction a).comp (pushforwardComponentsAdjunction p)
  let R := (pushforwardComponentsAdjunction q).comp (pushforwardComponentsAdjunction b)
  apply (R.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
  refine (conjugateEquiv_counit L R (pushforwardComponentsSquare w).hom X).trans ?_
  erw [restrictionComponentsSquare_app w Y]
  exact (counit_square w Y).symm

/-- The descended construction has the same mate as the strict restriction square. -/
theorem derivedComponentBaseChange_eq :
    derivedComponentBaseChange w = pushforwardBaseChange w := by
  unfold derivedComponentBaseChange
  rw [conjugate_pushforwardComponentsSquare]
  rfl

/-- Proper base change for the map defined via descent and conjugation. -/
theorem isIso_derivedComponentBaseChange (sq : IsPullback a q p b)
    (hp : smoothMaps (opFunctor.map p)) : IsIso (derivedComponentBaseChange sq.w) := by
  rw [derivedComponentBaseChange_eq]
  exact isIso_pushforwardBaseChange sq hp

end
end LeanFormalizations.Quasicategories.RightFibrationCategory
