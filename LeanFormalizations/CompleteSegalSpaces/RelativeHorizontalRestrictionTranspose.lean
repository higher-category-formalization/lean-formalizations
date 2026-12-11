module

public import LeanFormalizations.CompleteSegalSpaces.HorizontalRestrictionTranspose
public import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestriction

import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction

/-!
# Transposition of relative weighted lifting tests

Transposing a simplicial-space map exchanges the two weights in a
relative lifting problem. The pullback equations keep track of both the
restricted family and its image under the simplicial-space map. This
gives the relative form of the weighted tests in Riehl–Verity,
*Elements of ∞-Category Theory*, C.4.15, C.5.5 and E.1.3.
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite MonoidalCategory
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- Transposing a weighted family commutes with applying a map of simplicial spaces. -/
theorem horizontalWeightedMapTranspose_target {X Y : BisimplicialSet.{u}}
    (f : X ⟶ Y) {K B : SSet.{u}} (g : B ⟶ horizontalWeightedLimit X K) :
    horizontalWeightedMapTranspose Y K B (g ≫ horizontalWeightedLimitMap f K) =
      horizontalWeightedMapTranspose X K B g ≫
        horizontalWeightedLimitMap (horizontalColumnFunctors.flip.map f) B := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro a
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro b
  rw [horizontalWeightedMapTranspose_app_apply]
  change ((f.app m).app n) (((g.app n) b).app m a) =
    ((f.app m).app n) ((((horizontalWeightedMapTranspose X K B g).app m) a).app n b)
  rw [horizontalWeightedMapTranspose_app_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem transposeRelativeHorizontalRestriction_hasLiftingProperty
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {K L A B : SSet.{u}} (i : K ⟶ L) (j : A ⟶ B)
    (h : HasLiftingProperty j (relativeHorizontalRestriction f i)) :
    HasLiftingProperty i (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map f) j) where
  sq_hasLift := by
    intro k l s
    let ft := horizontalColumnFunctors.flip.map f
    let p := pullback.fst (horizontalWeightedLimitMap ft A) (horizontalRestriction (transposeSimplicialSpace Y) j)
    let q := pullback.snd (horizontalWeightedLimitMap ft A) (horizontalRestriction (transposeSimplicialSpace Y) j)
    let lA := l ≫ p
    let lY := l ≫ q
    have hFirst : k ≫ horizontalRestriction (transposeSimplicialSpace X) j = i ≫ lA := by
      have h' := congrArg (fun g => g ≫ p) s.w
      change (k ≫ relativeHorizontalRestriction ft j) ≫ p = (i ≫ l) ≫ p at h'
      simpa only [Category.assoc, p, relativeHorizontalRestriction_fst, lA] using h'
    have hSecond : k ≫ horizontalWeightedLimitMap ft B = i ≫ lY := by
      have h' := congrArg (fun g => g ≫ q) s.w
      change (k ≫ relativeHorizontalRestriction ft j) ≫ q = (i ≫ l) ≫ q at h'
      simpa only [Category.assoc, q, relativeHorizontalRestriction_snd, lY] using h'
    have hTarget : lA ≫ horizontalWeightedLimitMap ft A =
        lY ≫ horizontalRestriction (transposeSimplicialSpace Y) j := by
      change (l ≫ p) ≫ horizontalWeightedLimitMap ft A =
        (l ≫ q) ≫ horizontalRestriction (transposeSimplicialSpace Y) j
      rw [Category.assoc, Category.assoc, pullback.condition]
    let a := (horizontalWeightedMapTranspose X L A).symm lA
    let bX := (horizontalWeightedMapTranspose X K B).symm k
    let bY := (horizontalWeightedMapTranspose Y L B).symm lY
    have ha : horizontalWeightedMapTranspose X L A a = lA := Equiv.apply_symm_apply _ _
    have hbX : horizontalWeightedMapTranspose X K B bX = k := Equiv.apply_symm_apply _ _
    have hbY : horizontalWeightedMapTranspose Y L B bY = lY := Equiv.apply_symm_apply _ _
    have hPullback : bX ≫ horizontalWeightedLimitMap f K = bY ≫ horizontalRestriction Y i := by
      apply (horizontalWeightedMapTranspose Y K B).injective
      rw [horizontalWeightedMapTranspose_target, horizontalWeightedMapTranspose_restrict, hbX, hbY]
      exact hSecond
    let b : B ⟶ relativeHorizontalRestrictionTarget f i := pullback.lift bX bY hPullback
    have square : CommSq a j (relativeHorizontalRestriction f i) b := by
      constructor
      apply pullback.hom_ext
      · simp only [Category.assoc, relativeHorizontalRestriction_fst, b, pullback.lift_fst]
        apply (horizontalWeightedMapTranspose X K A).injective
        rw [horizontalWeightedMapTranspose_restrict, horizontalWeightedMapTranspose_precomp, ha, hbX]
        exact hFirst.symm
      · simp only [Category.assoc, relativeHorizontalRestriction_snd, b, pullback.lift_snd]
        apply (horizontalWeightedMapTranspose Y L A).injective
        rw [horizontalWeightedMapTranspose_target, horizontalWeightedMapTranspose_precomp, ha, hbY]
        exact hTarget
    let _ : square.HasLift := h.sq_hasLift square
    have hLiftX : square.lift ≫ horizontalRestriction X i = bX := by
      simpa only [Category.assoc, relativeHorizontalRestriction_fst, b, pullback.lift_fst] using
        congrArg (fun g => g ≫ pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)) square.fac_right
    have hLiftY : square.lift ≫ horizontalWeightedLimitMap f L = bY := by
      simpa only [Category.assoc, relativeHorizontalRestriction_snd, b, pullback.lift_snd] using
        congrArg (fun g => g ≫ pullback.snd (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)) square.fac_right
    refine CommSq.HasLift.mk'
      { l := horizontalWeightedMapTranspose X L B square.lift
        fac_left := ?_
        fac_right := ?_ }
    · rw [← horizontalWeightedMapTranspose_restrict, hLiftX, hbX]
    · apply pullback.hom_ext
      · change (_ ≫ relativeHorizontalRestriction ft j) ≫ p = lA
        rw [Category.assoc, relativeHorizontalRestriction_fst,
          ← horizontalWeightedMapTranspose_precomp, square.fac_left, ha]
      · change (_ ≫ relativeHorizontalRestriction ft j) ≫ q = lY
        rw [Category.assoc, relativeHorizontalRestriction_snd,
          ← horizontalWeightedMapTranspose_target, hLiftY, hbY]

set_option backward.isDefEq.respectTransparency false in
/-- Relative horizontal lifting exchanges the weight maps under the actual
transpose of the simplicial-space map. -/
theorem relativeHorizontalRestriction_hasLiftingProperty_iff_transpose
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {K L A B : SSet.{u}} (i : K ⟶ L) (j : A ⟶ B) :
    HasLiftingProperty j (relativeHorizontalRestriction f i) ↔
      HasLiftingProperty i (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map f) j) :=
  ⟨transposeRelativeHorizontalRestriction_hasLiftingProperty f i j,
    transposeRelativeHorizontalRestriction_hasLiftingProperty (horizontalColumnFunctors.flip.map f) j i⟩

-- The two cofaces select opposite endpoints. A horizontal arrow varying
-- in the first coordinate is mapped to one varying in the second by the
-- swap, and transposition gives a lift for the actual relative square.
set_option backward.isDefEq.respectTransparency false in
example :
    let D := (Δ[1] : SSet.{0})
    let X := verticallyDiscrete.obj (D ⊗ D)
    let e := verticallyDiscrete.mapIso (β_ D D)
    let f := e.hom
    let i : (Δ[0] : SSet.{0}) ⟶ D := SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
    let j : (Δ[0] : SSet.{0}) ⟶ D := SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    let c := SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2))
    let g : D ⟶ horizontalWeightedLimit X D := SSet.const (lift (𝟙 D) c)
    let l := horizontalWeightedMapTranspose X D D g
    let ft := horizontalColumnFunctors.flip.map f
    let r := relativeHorizontalRestriction ft j
    ∃ k : D ⟶ horizontalWeightedLimit (transposeSimplicialSpace X) D,
      i ≫ k = i ≫ l ∧ k ≫ r = l ≫ r ∧
      k ≫ horizontalRestriction (transposeSimplicialSpace X) j =
        l ≫ horizontalRestriction (transposeSimplicialSpace X) j ∧
      k ≫ horizontalWeightedLimitMap ft D = l ≫ horizontalWeightedLimitMap ft D := by
  intro D X e f i j c g l ft r
  let : IsIso f := e.isIso_hom
  let : IsIso (horizontalWeightedLimitMap f (Δ[0] : SSet.{0})) :=
    Functor.map_isIso (horizontalWeightedLimitFunctor (Δ[0] : SSet.{0})) f
  let : IsIso (horizontalWeightedLimitMap f D) :=
    Functor.map_isIso (horizontalWeightedLimitFunctor D) f
  let p := pullback.snd (horizontalWeightedLimitMap f (Δ[0] : SSet.{0})) (horizontalRestriction X i)
  have hComp : IsIso (relativeHorizontalRestriction f i ≫ p) := by
    change IsIso (relativeHorizontalRestriction f i ≫
      pullback.snd (horizontalWeightedLimitMap f (Δ[0] : SSet.{0})) (horizontalRestriction X i))
    rw [relativeHorizontalRestriction_snd]
    infer_instance
  let : IsIso p := by dsimp only [p]; infer_instance
  let : IsIso (relativeHorizontalRestriction f i) := IsIso.of_isIso_comp_right _ p
  have h : HasLiftingProperty i r :=
    (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose f i j).1 inferInstance
  have s : CommSq (i ≫ l) i r (l ≫ r) := ⟨Category.assoc i l r⟩
  let _ : s.HasLift := h.sq_hasLift s
  refine ⟨s.lift, s.fac_left, s.fac_right, ?_, ?_⟩
  · simpa only [r, Category.assoc, relativeHorizontalRestriction_fst] using
      congrArg (fun m => m ≫ pullback.fst (horizontalWeightedLimitMap ft _) (horizontalRestriction _ j)) s.fac_right
  · simpa only [r, Category.assoc, relativeHorizontalRestriction_snd] using
      congrArg (fun m => m ≫ pullback.snd (horizontalWeightedLimitMap ft _) (horizontalRestriction _ j)) s.fac_right

end LeanFormalizations.CompleteSegalSpaces
