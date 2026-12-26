module

public import LeanFormalizations.Quasicategories.RightFibrationComponentPushforward
public import LeanFormalizations.Quasicategories.ProperRightReplacement
public import Mathlib.CategoryTheory.Adjunction.Mates
import LeanFormalizations.Quasicategories.LeftFibrationSmooth

/-!
# Proper base change on right-fibration components

The pullback square on components has an inverse mate under the two pushforward
adjunctions. Its components are represented by strict extensions of the restricted
replacement unit. Properness on the postcomposition leg makes this mate invertible.

This is the component-category comparison toward Cisinski 4.4.8.5. The hypothesis
is preservation of left anodynes by pullback along the postcomposition leg. The
source convention for 4.4.26 and comparison with the contravariant model remain
separate questions.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open CategoryTheory.Functor

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory

open SimplicialComponents

noncomputable section

variable {A' A B' B : SSet.{u}} {q : A' ⟶ B'} {a : A' ⟶ A} {p : A ⟶ B} {b : B' ⟶ B}

private theorem pasted (X : Over B) (p : A ⟶ B) (a : A' ⟶ A) :
    IsPullback (pullback.fst (pullback.snd X.hom p) a ≫ pullback.fst X.hom p)
      (pullback.snd (pullback.snd X.hom p) a) X.hom (a ≫ p) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

variable (w : a ≫ p = q ≫ b)

include w in
private theorem pastedLeft (X : Over B) :
    IsPullback (pullback.fst (pullback.snd X.hom p) a ≫ pullback.fst X.hom p)
      (pullback.snd (pullback.snd X.hom p) a) X.hom (q ≫ b) := by
  rw [← w]
  exact pasted X p a

private def iteratedRestrictionIso (X : Over B) :
    (Over.pullback a).obj ((Over.pullback p).obj X) ≅
      (Over.pullback q).obj ((Over.pullback b).obj X) :=
  Over.isoMk ((pastedLeft w X).isoIsPullback _ _ (pasted X b q))
    ((pastedLeft w X).isoIsPullback_hom_snd _ _ (pasted X b q))

@[reassoc]
private theorem iteratedRestriction_fst (X : Over B) :
    (iteratedRestrictionIso w X).hom.left ≫ pullback.fst (pullback.snd X.hom b) q ≫
      pullback.fst X.hom b =
    pullback.fst (pullback.snd X.hom p) a ≫ pullback.fst X.hom p :=
  (pastedLeft w X).isoIsPullback_hom_fst _ _ (pasted X b q)

private theorem iteratedRestriction_naturality {X Y : Over B} (f : X ⟶ Y) :
    (Over.pullback a).map ((Over.pullback p).map f) ≫ (iteratedRestrictionIso w Y).hom =
      (iteratedRestrictionIso w X).hom ≫ (Over.pullback q).map ((Over.pullback b).map f) := by
  apply Over.OverMorphism.ext
  apply (pasted Y b q).hom_ext
  · simp only [Over.comp_left, Category.assoc, iteratedRestriction_fst,
      Over.pullback_map_left, Over.pullback_obj_hom, pullback.lift_fst_assoc, pullback.lift_fst,
      iteratedRestriction_fst_assoc]
  · exact (Over.w _).trans (Over.w _).symm

/-- The canonical iterated restriction on strict right fibrations. -/
def restrictionSquareIso (X : RightFibrationCategory B) :
    (pullbackOrdinary a).obj ((pullbackOrdinary p).obj X) ≅
      (pullbackOrdinary q).obj ((pullbackOrdinary b).obj X) :=
  InducedCategory.isoMk (iteratedRestrictionIso w X.obj)

private theorem restrictionSquare_naturality {X Y : RightFibrationCategory B} (f : X ⟶ Y) :
    (pullbackOrdinary a).map ((pullbackOrdinary p).map f) ≫ (restrictionSquareIso w Y).hom =
      (restrictionSquareIso w X).hom ≫ (pullbackOrdinary q).map ((pullbackOrdinary b).map f) :=
  InducedCategory.hom_ext (iteratedRestriction_naturality w f.hom)

/-- The component of the square preserves the projection to the original total space.
Its second projection is fixed by the slice equation over the new base. -/
theorem restrictionSquareIso_fst (X : RightFibrationCategory B) :
    (restrictionSquareIso w X).hom.hom.left ≫
      pullback.fst (pullback.snd X.obj.hom b) q ≫ pullback.fst X.obj.hom b =
    pullback.fst (pullback.snd X.obj.hom p) a ≫ pullback.fst X.obj.hom p :=
  iteratedRestriction_fst w X.obj

private theorem restrictTwice {X Y : RightFibrationCategory B} (f : X ⟶ Y)
    (p : A ⟶ B) (a : A' ⟶ A) :
    (componentFunctor (pullbackFunctor p) ⋙ componentFunctor (pullbackFunctor a)).map
        ((projection _).map f) =
      (projection _).map ((pullbackOrdinary a).map ((pullbackOrdinary p).map f)) :=
  (congrArg (componentFunctor (pullbackFunctor a)).map
    (pullbackComponents_map_projection f p)).trans
      (pullbackComponents_map_projection ((pullbackOrdinary p).map f) a)

private theorem square_naturality {X Y : RightFibrationCategory B}
    (f : (projection _).obj X ⟶ (projection _).obj Y) :
    (componentFunctor (pullbackFunctor p) ⋙ componentFunctor (pullbackFunctor a)).map f ≫
      (projection (RightFibrationCategory A')).map (restrictionSquareIso w Y).hom =
    (projection (RightFibrationCategory A')).map (restrictionSquareIso w X).hom ≫
      (componentFunctor (pullbackFunctor b) ⋙ componentFunctor (pullbackFunctor q)).map f := by
  obtain ⟨f, rfl⟩ := (projection (RightFibrationCategory B)).map_surjective f
  let P := projection (RightFibrationCategory A')
  refine (congrArg (· ≫ P.map (restrictionSquareIso w Y).hom) (restrictTwice f p a)).trans ?_
  refine Eq.trans ?_ (congrArg (P.map (restrictionSquareIso w X).hom ≫ ·)
    (restrictTwice f b q).symm)
  exact (P.map_comp _ _).symm.trans
    ((congrArg P.map (restrictionSquare_naturality w f)).trans (P.map_comp _ _))

/-- The canonical square of restrictions on RFib component categories. -/
def restrictionComponentsSquare :
    componentFunctor (pullbackFunctor p) ⋙ componentFunctor (pullbackFunctor a) ≅
      componentFunctor (pullbackFunctor b) ⋙ componentFunctor (pullbackFunctor q) :=
  NatIso.ofComponents
    (fun X ↦ (projection (RightFibrationCategory A')).mapIso (restrictionSquareIso w X))
    (fun {X Y} f ↦ square_naturality w (X := X) (Y := Y) f)

theorem restrictionComponentsSquare_app (X : RightFibrationCategory B) :
    (restrictionComponentsSquare w).hom.app ((projection _).obj X) =
      (projection (RightFibrationCategory A')).map (restrictionSquareIso w X).hom := by rfl

/-- The inverse mate of the canonical square of restrictions. -/
@[expose] def pushforwardBaseChange :
    componentFunctor (pullbackFunctor a) ⋙ pushforwardComponents q ⟶
      pushforwardComponents p ⋙ componentFunctor (pullbackFunctor b) :=
  (mateEquiv (pushforwardComponentsAdjunction p) (pushforwardComponentsAdjunction q)).symm
    (restrictionComponentsSquare w).hom

variable (sq : IsPullback a q p b)

/-- The ordinary slice comparison before right-fibrant replacement. -/
def strictPostcompositionIso (F : Over A) :
    (Over.map q).obj ((Over.pullback a).obj F) ≅
      (Over.pullback b).obj ((Over.map p).obj F) :=
  let h := (IsPullback.of_hasPullback F.hom a).paste_vert sq
  Over.isoMk h.isoPullback h.isoPullback_hom_snd

@[reassoc]
theorem strictPostcompositionIso_fst (F : Over A) :
    (strictPostcompositionIso sq F).hom.left ≫ pullback.fst (F.hom ≫ p) b =
      pullback.fst F.hom a :=
  ((IsPullback.of_hasPullback F.hom a).paste_vert sq).isoPullback_hom_fst

private theorem transpose_fst {F : Over A} {Y : Over B} (i : (Over.map p).obj F ⟶ Y) :
    ((Over.mapPullbackAdj p).homEquiv F Y i).left ≫ pullback.fst Y.hom p = i.left := by
  simp [Over.mapPullbackAdj]

private theorem transpose_strictComparison (F : RightFibrationCategory A)
    (Y : RightFibrationCategory B) (i : (Over.map p).obj F.obj ⟶ Y.obj) :
    (pullbackOrdinary a).map (pushforwardTranspose p (F := F) (Y := Y) i) ≫
      (restrictionSquareIso sq.w Y).hom =
    pushforwardTranspose q (F := (pullbackOrdinary a).obj F) (Y := (pullbackOrdinary b).obj Y)
      ((strictPostcompositionIso sq F.obj).hom ≫ (Over.pullback b).map i) := by
  apply InducedCategory.hom_ext
  apply Over.OverMorphism.ext
  apply (pasted Y.obj b q).hom_ext
  · change (((Over.pullback a).map ((Over.mapPullbackAdj p).homEquiv F.obj Y.obj i)).left ≫
        (restrictionSquareIso sq.w Y).hom.hom.left) ≫ _ =
      ((Over.mapPullbackAdj q).homEquiv ((Over.pullback a).obj F.obj)
        ((Over.pullback b).obj Y.obj)
        ((strictPostcompositionIso sq F.obj).hom ≫ (Over.pullback b).map i)).left ≫ _
    erw [Category.assoc, restrictionSquareIso_fst]
    erw [← Category.assoc _ (pullback.fst _ q), transpose_fst]
    simp only [Over.comp_left, Over.pullback_map_left, Over.pullback_obj_hom, Over.map_obj_hom,
      Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, transpose_fst,
      strictPostcompositionIso_fst_assoc]
  · exact (Over.w _).trans (Over.w _).symm

variable (F : RightFibrationCategory A)

private theorem transportedUnit :
    rightAnodyneExtensions ((strictPostcompositionIso sq F.obj).inv ≫
      pushforwardUnit q ((pullbackOrdinary a).obj F)).left :=
  rightFibrations.llp.comp_mem (strictPostcompositionIso sq F.obj).inv.left
    (pushforwardUnit q ((pullbackOrdinary a).obj F)).left (rightFibrations.llp.of_isIso _)
    (rightAnodyne_pushforwardUnit _ _)

/-- An actual comparison from the replacement of the restricted postcomposition
to the restriction of the replacement. The strict pullback identification is explicit. -/
theorem exists_pushforwardComparison :
    ∃ c : pushforwardObject q ((pullbackOrdinary a).obj F) ⟶
        (pullbackOrdinary b).obj (pushforwardObject p F),
      pushforwardUnit q ((pullbackOrdinary a).obj F) ≫ c.hom =
        (strictPostcompositionIso sq F.obj).hom ≫ (Over.pullback b).map (pushforwardUnit p F) := by
  let d := strictPostcompositionIso sq F.obj
  let j := pushforwardUnit q ((pullbackOrdinary a).obj F)
  obtain ⟨c, hc⟩ := exists_rightReplacementComparison b (R := pushforwardObject p F)
    (R' := pushforwardObject q ((pullbackOrdinary a).obj F)) (pushforwardUnit p F) _
    (transportedUnit sq F)
  refine ⟨c, ?_⟩
  rw [← hc]
  exact ((Category.assoc d.hom (d.inv ≫ j) c.hom).symm.trans
    (congrArg (· ≫ c.hom) (d.hom_inv_id_assoc j))).symm

private theorem transpose_baseChange :
    (pushforwardComponentsAdjunction q).homEquiv
        ((projection _).obj ((pullbackOrdinary a).obj F))
        ((projection _).obj ((pullbackOrdinary b).obj (pushforwardObject p F)))
        ((pushforwardBaseChange w).app ((projection _).obj F)) =
      (componentFunctor (pullbackFunctor a)).map
          ((pushforwardComponentsAdjunction p).unit.app ((projection _).obj F)) ≫
        (restrictionComponentsSquare w).hom.app ((projection _).obj (pushforwardObject p F)) := by
  erw [Adjunction.homEquiv_unit]
  exact (unit_mateEquiv_symm (pushforwardComponentsAdjunction p)
    (pushforwardComponentsAdjunction q) (restrictionComponentsSquare w).hom
    ((projection _).obj F)).symm

variable (c : pushforwardObject q ((pullbackOrdinary a).obj F) ⟶
    (pullbackOrdinary b).obj (pushforwardObject p F))
    (hc : pushforwardUnit q ((pullbackOrdinary a).obj F) ≫ c.hom =
      (strictPostcompositionIso sq F.obj).hom ≫ (Over.pullback b).map (pushforwardUnit p F))

include hc in
/-- Each strict extension represents the component of the actual inverse mate.
The identification does not require properness. -/
theorem pushforwardBaseChange_app :
    (pushforwardBaseChange sq.w).app ((projection _).obj F) =
      (projection (RightFibrationCategory B')).map c := by
  let X := (pullbackOrdinary a).obj F
  let Y := pushforwardObject p F
  let Z := (pullbackOrdinary b).obj Y
  let P := projection (RightFibrationCategory A')
  let R := componentFunctor (pullbackFunctor a)
  let i := pushforwardUnit p F
  let u := pushforwardTranspose p (F := F) (Y := Y) i
  apply ((pushforwardComponentsAdjunction q).homEquiv ((projection _).obj X)
    ((projection _).obj Z)).injective
  refine (transpose_baseChange sq.w F).trans (Eq.trans ?_
    (pushforwardComponentsAdjunction_homEquiv q X Z c).symm)
  have h₁ : R.map ((pushforwardComponentsAdjunction p).unit.app ((projection _).obj F)) =
      P.map ((pullbackOrdinary a).map u) :=
    (congrArg R.map (pushforwardComponentsAdjunction_unit p F)).trans
      (pullbackComponents_map_projection u a)
  have h₂ := restrictionComponentsSquare_app sq.w Y
  refine (congrArg₂ (· ≫ ·) h₁ h₂).trans ?_
  refine (P.map_comp _ _).symm.trans (congrArg P.map ?_)
  refine (transpose_strictComparison sq F Y i).trans ?_
  exact congrArg (pushforwardTranspose q (F := X) (Y := Z)) hc.symm

include hc in
/-- Properness makes every such strict representative a pointwise equivalence. -/
theorem pointwise_pushforwardComparison (hp : smoothMaps (opFunctor.map p)) :
    pointwiseEquivalences B' c := by
  have he : smoothMaps (opFunctor.map ((Over.map p).obj F.obj).hom) := by
    change smoothMaps (opFunctor.map (F.obj.hom ≫ p))
    rw [opFunctor.map_comp]
    exact smoothMaps_comp _ _ (smoothMaps_of_leftFibrations
      ((rightFibrations_iff_op_leftFibrations _).1 F.property)) hp
  refine (properRightReplacementComparison b (R := pushforwardObject p F)
    (R' := pushforwardObject q ((pullbackOrdinary a).obj F)) he
    (pushforwardUnit p F) (rightAnodyne_pushforwardUnit p F) _
    (transportedUnit sq F) c ?_).1
  let d := strictPostcompositionIso sq F.obj
  exact (Category.assoc _ _ _).trans ((congrArg (d.inv ≫ ·) hc).trans
    (d.inv_hom_id_assoc _))

/-- Proper base change on components. The restriction leg is arbitrary. -/
theorem isIso_pushforwardBaseChange (hp : smoothMaps (opFunctor.map p)) :
    IsIso (pushforwardBaseChange sq.w) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro X
  let F : RightFibrationCategory A := X
  obtain ⟨c, hc⟩ := exists_pushforwardComparison sq F
  change IsIso ((pushforwardBaseChange sq.w).app ((projection _).obj F))
  rw [pushforwardBaseChange_app sq F c hc]
  exact (pointwiseEquivalences_iff_isIso_projection_map c).1
    (pointwise_pushforwardComparison sq F c hc hp)

end

end LeanFormalizations.Quasicategories.RightFibrationCategory
