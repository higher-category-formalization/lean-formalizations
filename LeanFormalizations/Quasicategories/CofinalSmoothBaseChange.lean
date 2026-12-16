module

public import LeanFormalizations.Quasicategories.Cofinality
public import LeanFormalizations.Quasicategories.CofinalRestriction
public import LeanFormalizations.Quasicategories.LeftFibrationSmooth

/-!
# Base change of right cofinal maps along smooth maps

HTT Remark 4.1.2.10 (April 9 2017, printed p. 232): in a pullback square
along a smooth map, the pullback of a cofinal map is cofinal. Here smoothness
is the criterion of HTT Proposition 4.1.2.8(1), adopted by Definition 4.1.2.9.

A right cofinal map `f : A ⟶ B` factors as a right-anodyne map followed by a
right fibration with the right lifting property against monomorphisms. Along a smooth map `p : E ⟶ B`
the right-anodyne leg pulls back to a right-anodyne map. The trivial leg pulls
back to a right fibration with the same lifting property. The factor criterion
then shows that the pulled-back leg into `E` is right cofinal. Stability of
cofinality under arbitrary pullback is not asserted.
-/

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

@[expose] public section

variable {A B E A' : SSet.{u}}

/-- HTT Remark 4.1.2.10. Right cofinal maps are stable under pullback along
smooth maps: in a pullback square of `f` along a smooth `p`, the leg into `E`
is right cofinal. -/
theorem IsRightCofinal.of_isPullback_smooth {f : A ⟶ B} {p : E ⟶ B} {g : A' ⟶ A}
    {f' : A' ⟶ E} (sq : IsPullback g f' f p) (hf : IsRightCofinal f) (hp : smoothMaps p) :
    IsRightCofinal f' := by
  let F := factorizationData rightAnodyneExtensions rightFibrations f
  have hq : (monomorphisms SSet.{u}).rlp F.p := (isRightCofinal_iff_rlp_rightFactor f F).1 hf
  -- The right-anodyne leg as a map over `B`, and its base change along `p`.
  let φ : Over.mk f ⟶ Over.mk F.p := Over.homMk F.i F.fac
  let j : pullback f p ⟶ pullback F.p p := ((Over.pullback p).map φ).left
  have hj : rightAnodyneExtensions j := hp φ F.hi
  have hjs : j ≫ pullback.snd F.p p = pullback.snd f p := Over.w ((Over.pullback p).map φ)
  let i' : A' ⟶ pullback F.p p := sq.isoPullback.hom ≫ j
  have hi' : rightAnodyneExtensions i' := by
    unfold rightAnodyneExtensions at hj ⊢
    exact rightFibrations.llp.comp_mem _ _ (rightFibrations.llp.of_isIso _) hj
  let F' : MapFactorizationData rightAnodyneExtensions rightFibrations f' :=
    { Z := pullback F.p p
      i := i'
      p := pullback.snd F.p p
      fac := by
        simp only [i', Category.assoc, hjs, IsPullback.isoPullback_hom_snd]
      hi := hi'
      hp := rightFibrations.of_isPullback (IsPullback.of_hasPullback F.p p) F.hp }
  exact (isRightCofinal_iff_rlp_rightFactor f' F').2
    ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback F.p p) hq)

/-- The left-fibration instance, from HTT Remark 4.1.2.10 and the left-fibration
case of HTT Proposition 4.1.2.15: right cofinal maps pull back to right cofinal
maps along left fibrations. -/
theorem IsRightCofinal.of_isPullback_leftFibration {f : A ⟶ B} {p : E ⟶ B} {g : A' ⟶ A}
    {f' : A' ⟶ E} (sq : IsPullback g f' f p) (hf : IsRightCofinal f) (hp : leftFibrations p) :
    IsRightCofinal f' :=
  hf.of_isPullback_smooth sq (smoothMaps_of_leftFibrations hp)

/-- Application to the pulled shape: along the pulled-back leg into a smooth `p`,
a cocone in a quasicategory is a colimit cocone exactly when its restriction is. -/
theorem IsRightCofinal.isColimitCocone_iff_of_isPullback_smooth {X : SSet.{u}} [X.Quasicategory]
    {f : A ⟶ B} {p : E ⟶ B} {g : A' ⟶ A} {f' : A' ⟶ E} (sq : IsPullback g f' f p)
    (hf : IsRightCofinal f) (hp : smoothMaps p) (d : E ⟶ X) (c : (joinExtensions d) _⦋0⦌) :
    IsColimitCocone d c ↔ IsColimitCocone (f' ≫ d) ((joinExtensionsRestrict f' d).app _ c) :=
  (hf.of_isPullback_smooth sq hp).isColimitCocone_iff d c

/-- A right-anodyne map pulled back along a left fibration is right cofinal. -/
example {f : A ⟶ B} {p : E ⟶ B} (hf : rightAnodyneExtensions f) (hp : leftFibrations p) :
    IsRightCofinal (pullback.snd f p) :=
  (isRightCofinal_of_rightAnodyne hf).of_isPullback_leftFibration
    (IsPullback.of_hasPullback f p) hp

end

end LeanFormalizations.Quasicategories
