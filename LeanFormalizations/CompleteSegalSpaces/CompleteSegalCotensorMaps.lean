module

public import LeanFormalizations.InfinityCosmos.SimplicialCotensorMaps
public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalLeibnizCotensor

import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Universal cotensor maps for complete Segal spaces

The native maps of vertically discrete cotensors satisfy the evaluation
equations of the actual complete Segal simplicial enrichment. Thus the
universal Leibniz map uses the established conical pullback and inherits
the Reedy fibration theorem.
-/

@[expose] public section

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed SimplicialCategory
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces
open InfinityCosmos

set_option backward.isDefEq.respectTransparency false in
private theorem eHomWhiskerRight_eq_rowZero_pre {A B : CompleteSegalSpace.{u}} (f : A ⟶ B)
    (X : CompleteSegalSpace.{u}) :
    eHomWhiskerRight SSet.{u} f X = rowZero.map ((pre f.hom).app X.obj) := by
  let H := (ihom A.obj).obj B.obj
  let J := (ihom B.obj).obj X.obj
  change (λ_ (rowZero.obj J)).inv ≫ rowZeroUnitHomEquiv H (curry' f.hom) ▷ rowZero.obj J ≫
    Functor.LaxMonoidal.μ rowZero H J ≫ rowZero.map (MonoidalClosed.comp A.obj B.obj X.obj) = _
  rw [rowZeroUnitHomEquiv_apply, comp_whiskerRight_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chosen native restriction satisfies the simplicial cotensor evaluation equation. -/
theorem completeSegalSpaceCotensorEval_restriction {K L : SSet.{u}}
    (i : K ⟶ L) (A : CompleteSegalSpace.{u}) :
    completeSegalSpaceCotensorEval K A ≫
      eHomWhiskerRight SSet.{u} (completeSegalSpaceCotensorRestriction i A) A =
      i ≫ completeSegalSpaceCotensorEval L A := by
  rw [eHomWhiskerRight_eq_rowZero_pre]
  dsimp only [completeSegalSpaceCotensorEval]
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
  congr 1
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry]
  change (pre (verticallyDiscrete.map i)).app A.obj ▷ verticallyDiscrete.obj K ≫
      (β_ _ _).hom ≫ (ihom.ev (verticallyDiscrete.obj K)).app A.obj =
    (ihom (verticallyDiscrete.obj L)).obj A.obj ◁ verticallyDiscrete.map i ≫
      (β_ _ _).hom ≫ (ihom.ev (verticallyDiscrete.obj L)).app A.obj
  rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right_assoc,
    id_tensor_pre_app_comp_ev]

set_option backward.isDefEq.respectTransparency false in
/-- The chosen native postcomposition satisfies the simplicial cotensor evaluation equation. -/
theorem completeSegalSpaceCotensorEval_map (K : SSet.{u})
    {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y) :
    completeSegalSpaceCotensorEval K Y ≫
      eHomWhiskerRight SSet.{u} (completeSegalSpaceCotensorMap K f) Y =
      completeSegalSpaceCotensorEval K X ≫
        eHomWhiskerLeft SSet.{u} (completeSegalSpaceCotensorObj K X) f := by
  rw [eHomWhiskerRight_eq_rowZero_pre, eHomWhiskerLeft_eq_rowZero_map]
  dsimp only [completeSegalSpaceCotensorEval]
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_right]
  congr 1
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_natural_right, uncurry_curry, uncurry_curry]
  change (ihom (verticallyDiscrete.obj K)).map f.hom ▷ verticallyDiscrete.obj K ≫
      (β_ _ _).hom ≫ (ihom.ev (verticallyDiscrete.obj K)).app Y.obj =
    (β_ _ _).hom ≫ (ihom.ev (verticallyDiscrete.obj K)).app X.obj ≫ f.hom
  rw [BraidedCategory.braiding_naturality_left_assoc]
  exact congrArg (fun q ↦
    (β_ ((ihom (verticallyDiscrete.obj K)).obj X.obj) (verticallyDiscrete.obj K)).hom ≫ q)
    ((ihom.ev (verticallyDiscrete.obj K)).naturality f.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Universal restriction agrees with the actual complete Segal cotensor restriction. -/
theorem completeSegalSpaceSimplicialCotensor_restrict {K L : SSet.{u}}
    (i : K ⟶ L) (A : CompleteSegalSpace.{u}) :
    (completeSegalSpaceSimplicialCotensor L A).restrict
      (completeSegalSpaceSimplicialCotensor K A) i = completeSegalSpaceCotensorRestriction i A := by
  apply ((completeSegalSpaceSimplicialCotensor K A).homEquiv _).injective
  simp only [SimplicialCotensor.homEquiv_apply, SimplicialCotensor.eval_restrict]
  exact (completeSegalSpaceCotensorEval_restriction i A).symm

set_option backward.isDefEq.respectTransparency false in
/-- Universal postcomposition agrees with the actual complete Segal cotensor map. -/
theorem completeSegalSpaceSimplicialCotensor_postcompose (K : SSet.{u})
    {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y) :
    (completeSegalSpaceSimplicialCotensor K X).postcompose
      (completeSegalSpaceSimplicialCotensor K Y) f = completeSegalSpaceCotensorMap K f := by
  apply ((completeSegalSpaceSimplicialCotensor K Y).homEquiv _).injective
  simp only [SimplicialCotensor.homEquiv_apply, SimplicialCotensor.eval_postcompose]
  exact (completeSegalSpaceCotensorEval_map K f).symm

set_option backward.isDefEq.respectTransparency false in
/-- The universal Leibniz cospan for a Reedy fibration has a conical pullback. -/
theorem completeSegalSpaceSimplicialCotensor_hasConicalLeibnizPullback {K L : SSet.{u}}
    (i : K ⟶ L) {X Y : CompleteSegalSpace.{u}} {f : X ⟶ Y} (hf : IsReedyFibration f.hom) :
    HasConicalPullback SSet.{u}
      ((completeSegalSpaceSimplicialCotensor K X).postcompose (completeSegalSpaceSimplicialCotensor K Y) f)
      ((completeSegalSpaceSimplicialCotensor L Y).restrict (completeSegalSpaceSimplicialCotensor K Y) i) := by
  rw [completeSegalSpaceSimplicialCotensor_postcompose, completeSegalSpaceSimplicialCotensor_restrict]
  exact hasConicalPullback_completeSegalSpaceLeibnizCotensor i hf

set_option backward.isDefEq.respectTransparency false in
/-- The actual universal Leibniz map along a monomorphism is Reedy. -/
theorem completeSegalSpaceSimplicialCotensor_leibniz_isReedyFibration {K L : SSet.{u}}
    (i : K ⟶ L) [Mono i] {X Y : CompleteSegalSpace.{u}} {f : X ⟶ Y} (hf : IsReedyFibration f.hom) :
    let S := completeSegalSpaceSimplicialCotensor L X
    let T := completeSegalSpaceSimplicialCotensor K X
    let U := completeSegalSpaceSimplicialCotensor L Y
    let V := completeSegalSpaceSimplicialCotensor K Y
    letI : HasPullback (T.postcompose V f) (U.restrict V i) :=
      (completeSegalSpaceSimplicialCotensor_hasConicalLeibnizPullback i hf).toHasLimit
    IsReedyFibration (SimplicialCotensor.leibnizMap S T U V i f).hom := by
  intro S T U V
  let : HasPullback (T.postcompose V f) (U.restrict V i) :=
    (completeSegalSpaceSimplicialCotensor_hasConicalLeibnizPullback i hf).toHasLimit
  have transport {a : T.obj ⟶ V.obj} {b : U.obj ⟶ V.obj}
      (ha : a = completeSegalSpaceCotensorMap K f)
      (hb : b = completeSegalSpaceCotensorRestriction i Y)
      [HasPullback a b] {r : S.obj ⟶ T.obj} {s : S.obj ⟶ U.obj}
      (hr : r = completeSegalSpaceCotensorRestriction i X)
      (hs : s = completeSegalSpaceCotensorMap L f)
      (h : r ≫ a = s ≫ b) : IsReedyFibration (pullback.lift r s h).hom := by
    subst a
    subst b
    subst r
    subst s
    exact isReedyFibration_completeSegalSpaceLeibnizCotensorMap i hf
  exact transport (completeSegalSpaceSimplicialCotensor_postcompose K f)
    (completeSegalSpaceSimplicialCotensor_restrict i Y) (completeSegalSpaceSimplicialCotensor_restrict i X)
    (completeSegalSpaceSimplicialCotensor_postcompose L f) (SimplicialCotensor.restrict_postcompose S T U V i f)

-- Restrict a one-simplex family along its boundary over the walking
-- arrow. Check both components of the universal Leibniz map in the
-- actual conical pullback.
set_option backward.isDefEq.respectTransparency false in
example :
    let Y := coherentNerveOnQCat.obj (⟨nerve (Fin 2), inferInstance⟩ : SSet.QCat.{0})
    let D : CompleteSegalSpace.{0} := ⟨constantDiscrete Bool, isCompleteSegalSpaceSpec_constantDiscrete Bool⟩
    let p := terminal.from D
    let g := terminal.from Y
    let hp := completeSegalSpace_isReedyFibration_terminal_from D
    letI : HasLimit (cospan p g) := (hasConicalPullbackOfReedyFibration p g hp).toHasLimit
    let X := pullback p g
    let f := pullback.snd p g
    let K := (SSet.boundary.{0} 1).toSSet
    let L := (Δ[1] : SSet.{0})
    let i := (SSet.boundary.{0} 1).ι
    let S := completeSegalSpaceSimplicialCotensor L X
    let T := completeSegalSpaceSimplicialCotensor K X
    let U := completeSegalSpaceSimplicialCotensor L Y
    let V := completeSegalSpaceSimplicialCotensor K Y
    let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{0}
    letI : CreatesLimit (cospan p g) I := createsPullbackOfReedyFibration p g hp
    let hf : IsReedyFibration f.hom :=
      isReedyFibration_of_isPullback (I.map_isPullback (IsPullback.of_hasPullback p g)) hp
    let a := T.postcompose V f
    let b := U.restrict V i
    letI : HasPullback a b := (completeSegalSpaceSimplicialCotensor_hasConicalLeibnizPullback i hf).toHasLimit
    let q := S.leibnizMap T U V i f
    IsReedyFibration q.hom ∧
      q ≫ pullback.fst a b = completeSegalSpaceCotensorRestriction i X ∧
      q ≫ pullback.snd a b = completeSegalSpaceCotensorMap L f := by
  intro Y D p g hp X f K L i S T U V I hf a b q
  have : Mono i := inferInstanceAs (Mono ((SSet.boundary.{0} 1).ι))
  let : HasPullback a b := (completeSegalSpaceSimplicialCotensor_hasConicalLeibnizPullback i hf).toHasLimit
  refine ⟨completeSegalSpaceSimplicialCotensor_leibniz_isReedyFibration i hf, ?_, ?_⟩
  · exact (pullback.lift_fst _ _ _).trans (completeSegalSpaceSimplicialCotensor_restrict i X)
  · exact (pullback.lift_snd _ _ _).trans (completeSegalSpaceSimplicialCotensor_postcompose L f)

end LeanFormalizations.CompleteSegalSpaces
