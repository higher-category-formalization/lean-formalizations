module

public import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestriction

import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction

/-!
# Base change of relative horizontal restriction

The two horizontal weighted-limit functors preserve pullbacks. Pasting
their pullback squares with the pullback defining the relative target
shows that a base change of simplicial-space maps induces a base change
of their actual relative restrictions. This supplies the relative
weighted form of pullback stability in Riehl–Verity,
*Elements of ∞-Category Theory*, C.4.15, C.5.5 and E.1.3.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {P X Z Y : BisimplicialSet.{u}} {a : P ⟶ X} {p : P ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
variable {K L : SSet.{u}}

/-- A commuting square of simplicial-space maps induces a comparison
between the relative weighted targets. -/
noncomputable def relativeHorizontalRestrictionTargetMap (s : CommSq a p f g) (i : K ⟶ L) :
    relativeHorizontalRestrictionTarget p i ⟶ relativeHorizontalRestrictionTarget f i :=
  pullback.map (horizontalWeightedLimitMap p K) (horizontalRestriction Z i)
    (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)
    (horizontalWeightedLimitMap a K) (horizontalWeightedLimitMap g L) (horizontalWeightedLimitMap g K)
    (((horizontalWeightedLimitFunctor K).map_commSq s).w.symm)
    ((horizontalRestrictionNatTrans i).naturality g).symm

/-- The first projection of the comparison maps the restricted source family. -/
@[reassoc (attr := simp)]
theorem relativeHorizontalRestrictionTargetMap_fst (s : CommSq a p f g) (i : K ⟶ L) :
    relativeHorizontalRestrictionTargetMap s i ≫
        pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction Y i) =
      pullback.fst (horizontalWeightedLimitMap p K) (horizontalRestriction Z i) ≫
        horizontalWeightedLimitMap a K :=
  pullback.lift_fst _ _ _

/-- The second projection of the comparison maps the whole target family. -/
@[reassoc (attr := simp)]
theorem relativeHorizontalRestrictionTargetMap_snd (s : CommSq a p f g) (i : K ⟶ L) :
    relativeHorizontalRestrictionTargetMap s i ≫
        pullback.snd (horizontalWeightedLimitMap f K) (horizontalRestriction Y i) =
      pullback.snd (horizontalWeightedLimitMap p K) (horizontalRestriction Z i) ≫
        horizontalWeightedLimitMap g L :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on relative targets gives the actual square of relative restrictions. -/
theorem relativeHorizontalRestriction_natural (s : CommSq a p f g) (i : K ⟶ L) :
    horizontalWeightedLimitMap a L ≫ relativeHorizontalRestriction f i =
      relativeHorizontalRestriction p i ≫ relativeHorizontalRestrictionTargetMap s i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, relativeHorizontalRestriction_fst, relativeHorizontalRestrictionTargetMap_fst]
    rw [relativeHorizontalRestriction_fst_assoc]
    exact (horizontalRestrictionNatTrans i).naturality a
  · simp only [Category.assoc, relativeHorizontalRestriction_snd, relativeHorizontalRestrictionTargetMap_snd]
    rw [relativeHorizontalRestriction_snd_assoc]
    exact ((horizontalWeightedLimitFunctor L).map_commSq s).w

set_option backward.isDefEq.respectTransparency false in
/-- Relative horizontal restriction carries an ambient pullback square of
simplicial spaces to a pullback square of simplicial sets. -/
theorem isPullback_relativeHorizontalRestriction_of_isPullback
    (h : IsPullback a p f g) (i : K ⟶ L) :
    IsPullback (horizontalWeightedLimitMap a L)
      (relativeHorizontalRestriction p i) (relativeHorizontalRestriction f i)
      (relativeHorizontalRestrictionTargetMap h.toCommSq i) := by
  let fK := horizontalWeightedLimitMap f K
  let pK := horizontalWeightedLimitMap p K
  let rY := horizontalRestriction Y i
  let rZ := horizontalRestriction Z i
  let m := relativeHorizontalRestrictionTargetMap h.toCommSq i
  let sndP := pullback.snd pK rZ
  let sndX := pullback.snd fK rY
  have hK : IsPullback (horizontalWeightedLimitMap a K) pK fK (horizontalWeightedLimitMap g K) :=
    (horizontalWeightedLimitFunctor K).map_isPullback h
  have hL : IsPullback (horizontalWeightedLimitMap a L) (horizontalWeightedLimitMap p L)
      (horizontalWeightedLimitMap f L) (horizontalWeightedLimitMap g L) :=
    (horizontalWeightedLimitFunctor L).map_isPullback h
  have hOuter : IsPullback (m ≫ pullback.fst fK rY) sndP fK (horizontalWeightedLimitMap g L ≫ rY) := by
    change IsPullback (relativeHorizontalRestrictionTargetMap h.toCommSq i ≫
        pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction Y i))
      sndP fK (horizontalWeightedLimitMap g L ≫ horizontalRestriction Y i)
    rw [relativeHorizontalRestrictionTargetMap_fst]
    have hg : horizontalWeightedLimitMap g L ≫ horizontalRestriction Y i =
        horizontalRestriction Z i ≫ horizontalWeightedLimitMap g K :=
      (horizontalRestrictionNatTrans i).naturality g
    rw [hg]
    exact (IsPullback.of_hasPullback pK rZ).paste_horiz hK
  have hBottom : IsPullback m sndP sndX (horizontalWeightedLimitMap g L) :=
    IsPullback.of_right hOuter (relativeHorizontalRestrictionTargetMap_snd h.toCommSq i)
      (IsPullback.of_hasPullback fK rY)
  refine IsPullback.of_bot ?_ (relativeHorizontalRestriction_natural h.toCommSq i) hBottom
  change IsPullback (horizontalWeightedLimitMap a L)
    (relativeHorizontalRestriction p i ≫
      pullback.snd (horizontalWeightedLimitMap p K) (horizontalRestriction Z i))
    (relativeHorizontalRestriction f i ≫
      pullback.snd (horizontalWeightedLimitMap f K) (horizontalRestriction Y i))
    (horizontalWeightedLimitMap g L)
  rw [relativeHorizontalRestriction_snd, relativeHorizontalRestriction_snd]
  exact hL

-- Pull back the projection of two walking arrows along the initial vertex,
-- then restrict the horizontal weight to its other vertex.
set_option backward.isDefEq.respectTransparency false in
example :
    let D := (Δ[1] : SSet.{0})
    let Y := verticallyDiscrete.obj D
    let Z := verticallyDiscrete.obj (Δ[0] : SSet.{0})
    let X := verticallyDiscrete.obj (D ⊗ D)
    let f : X ⟶ Y := verticallyDiscrete.map (CartesianMonoidalCategory.fst D D)
    let g : Z ⟶ Y := verticallyDiscrete.map (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))
    let a := pullback.fst f g
    let p := pullback.snd f g
    let i : (Δ[0] : SSet.{0}) ⟶ D := SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    let h := IsPullback.of_hasPullback f g
    let m := relativeHorizontalRestrictionTargetMap h.toCommSq i
    IsPullback (horizontalWeightedLimitMap a D) (relativeHorizontalRestriction p i)
        (relativeHorizontalRestriction f i) m ∧
      m ≫ pullback.fst (horizontalWeightedLimitMap f _) (horizontalRestriction Y i) =
        pullback.fst (horizontalWeightedLimitMap p _) (horizontalRestriction Z i) ≫
          horizontalWeightedLimitMap a _ ∧
      m ≫ pullback.snd (horizontalWeightedLimitMap f _) (horizontalRestriction Y i) =
        pullback.snd (horizontalWeightedLimitMap p _) (horizontalRestriction Z i) ≫
          horizontalWeightedLimitMap g D := by
  intro D Y Z X f g a p i h m
  exact ⟨isPullback_relativeHorizontalRestriction_of_isPullback h i,
    relativeHorizontalRestrictionTargetMap_fst h.toCommSq i,
    relativeHorizontalRestrictionTargetMap_snd h.toCommSq i⟩

end LeanFormalizations.CompleteSegalSpaces
