module

public import LeanFormalizations.Quasicategories.FibrationDuality
public import LeanFormalizations.Quasicategories.SmoothMaps

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Smoothness of the simplicial opposite

Simplicial reversal commutes with slice pullback and exchanges the left and
right anodyne classes. This gives the reversal of the first smoothness
criterion of [HTT Proposition 4.1.2.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L378-L418).
-/

open CategoryTheory Limits MorphismProperty

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- Reversing simplices commutes with the actual pullback functors between slices. -/
noncomputable def opSlicePullbackIso {X Y : SSet.{u}} (p : X ⟶ Y) :
    Over.pullback p ⋙ Over.post SSet.opFunctor ≅
      Over.post SSet.opFunctor ⋙ Over.pullback (SSet.opFunctor.map p) := by
  let F := SSet.opEquivalence.{u}.functor
  refine NatIso.ofComponents (fun A ↦ Over.isoMk (PreservesPullback.iso F A.hom p) ?_) ?_
  · exact PreservesPullback.iso_hom_snd F A.hom p
  · intro A B i
    apply Over.OverMorphism.ext
    change F.map ((Over.pullback p).map i).left ≫ (PreservesPullback.iso F B.hom p).hom =
      (PreservesPullback.iso F A.hom p).hom ≫ ((Over.pullback (F.map p)).map
        ((Over.post F).map i)).left
    apply pullback.hom_ext <;> simp only [Over.pullback_map_left]
    all_goals dsimp only [Over.post, Over.mk_hom, Over.homMk_left]
    · simp only [Category.assoc, pullback.lift_fst, PreservesPullback.iso_hom_fst,
        PreservesPullback.iso_hom_fst_assoc, ← Functor.map_comp]
      exact F.map_comp _ _
    · simp only [Category.assoc, pullback.lift_snd, PreservesPullback.iso_hom_snd,
        ← Functor.map_comp]

private noncomputable def opSlicePullbackArrowIso {X Y : SSet.{u}} (p : X ⟶ Y)
    {A B : Over Y} (i : A ⟶ B) :
    Arrow.mk (SSet.opFunctor.map ((Over.pullback p).map i).left) ≅
      Arrow.mk ((Over.pullback (SSet.opFunctor.map p)).map ((Over.post SSet.opFunctor).map i)).left :=
  ((Functor.mapArrowFunctor (Over Y) SSet).mapIso
    (Functor.isoWhiskerRight (opSlicePullbackIso p) (Over.forget X.op))).app (Arrow.mk i)

/-- The simplicial opposite of a map is smooth exactly when pullback along the
original map preserves left anodyne maps. -/
theorem smoothMaps_op_iff_preserves_leftAnodyne {X Y : SSet.{u}} (p : X ⟶ Y) :
    smoothMaps (SSet.opFunctor.map p) ↔
      ∀ ⦃A B : Over Y⦄ (i : A ⟶ B), leftAnodyneExtensions i.left →
        leftAnodyneExtensions ((Over.pullback p).map i).left := by
  constructor
  · intro hp A B i hi
    apply (leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).2
    exact (rightFibrations.llp.arrow_mk_iso_iff (opSlicePullbackArrowIso p i)).2
      (hp ((Over.post SSet.opFunctor).map i)
        ((leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).1 hi))
  · intro hp A B i hi
    let e := (Over.post (X := Y) SSet.opEquivalence.functor).asEquivalence
    let j := e.inverse.map i
    let counit : Arrow.mk (e.functor.map j) ≅ Arrow.mk i :=
      (Functor.mapArrowEquivalence e).counitIso.app (Arrow.mk i)
    have hj : leftAnodyneExtensions j.left :=
      (leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).2
        ((rightFibrations.llp.arrow_mk_iso_iff
          ((Over.forget Y.op).mapArrow.mapIso counit)).2 hi)
    have h := (leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).1 (hp j hj)
    exact (rightFibrations.llp.arrow_mk_iso_iff
      ((Over.pullback (SSet.opFunctor.map p) ⋙ Over.forget X.op).mapArrow.mapIso counit)).1
      ((rightFibrations.llp.arrow_mk_iso_iff (opSlicePullbackArrowIso p j)).1 h)

end LeanFormalizations.Quasicategories
