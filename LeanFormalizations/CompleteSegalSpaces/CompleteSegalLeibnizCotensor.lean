module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalConicalPullbacks
public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalSimplicialCotensor
public import LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Leibniz cotensors of complete Segal spaces

The two legs of the Leibniz cospan are the functorial cotensor
map and the restriction along the weight map. The first leg is
Reedy, so the inclusion creates their pullback and every native
simplicial representable preserves it. The actual map to that
chosen pullback is an ambient Leibniz cotensor and hence Reedy.
This gives the Leibniz cotensor clause of Riehl–Verity,
*Elements of ∞-Category Theory*, 1.2.1 and E.2.2.
-/

@[expose] public section

open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite Enriched
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u
namespace LeanFormalizations.CompleteSegalSpaces

/-- Postcomposition on the chosen complete Segal cotensor objects. -/
noncomputable def completeSegalSpaceCotensorMap (K : SSet.{u}) {X Y : CompleteSegalSpace.{u}}
    (f : X ⟶ Y) : completeSegalSpaceCotensorObj K X ⟶ completeSegalSpaceCotensorObj K Y :=
  ObjectProperty.homMk ((ihom (verticallyDiscrete.obj K)).map f.hom)

/-- Precomposition on the chosen complete Segal cotensor objects. -/
noncomputable def completeSegalSpaceCotensorRestriction {K L : SSet.{u}}
    (i : K ⟶ L) (X : CompleteSegalSpace.{u}) :
    completeSegalSpaceCotensorObj L X ⟶ completeSegalSpaceCotensorObj K X :=
  ObjectProperty.homMk ((pre (verticallyDiscrete.map i)).app X.obj)

/-- The Leibniz cospan has a conical pullback when the original
map is Reedy. -/
theorem hasConicalPullback_completeSegalSpaceLeibnizCotensor {K L : SSet.{u}}
    (i : K ⟶ L) {X Y : CompleteSegalSpace.{u}} {f : X ⟶ Y} (hf : IsReedyFibration f.hom) :
    HasConicalPullback SSet.{u} (completeSegalSpaceCotensorMap K f)
      (completeSegalSpaceCotensorRestriction i Y) :=
  hasConicalPullbackOfReedyFibration _ _ (isReedyFibration_ihom_verticallyDiscrete_map hf K)

set_option backward.isDefEq.respectTransparency false in
/-- The map from the larger cotensor into the chosen complete Segal
pullback that records the restricted family and its image. -/
noncomputable def completeSegalSpaceLeibnizCotensorMap {K L : SSet.{u}}
    (i : K ⟶ L) {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y)
    [HasPullback (completeSegalSpaceCotensorMap K f)
      (completeSegalSpaceCotensorRestriction i Y)] :
    completeSegalSpaceCotensorObj L X ⟶
      pullback (completeSegalSpaceCotensorMap K f) (completeSegalSpaceCotensorRestriction i Y) :=
  pullback.lift (completeSegalSpaceCotensorRestriction i X) (completeSegalSpaceCotensorMap L f) (by
    apply ObjectProperty.hom_ext
    exact ((pre (verticallyDiscrete.map i)).naturality f.hom).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Leibniz cotensor map along a simplicial monomorphism
is a Reedy fibration in the complete Segal full subcategory. -/
theorem isReedyFibration_completeSegalSpaceLeibnizCotensorMap {K L : SSet.{u}}
    (i : K ⟶ L) [Mono i] {X Y : CompleteSegalSpace.{u}} {f : X ⟶ Y}
    (hf : IsReedyFibration f.hom)
    [HasPullback (completeSegalSpaceCotensorMap K f)
      (completeSegalSpaceCotensorRestriction i Y)] :
    IsReedyFibration (completeSegalSpaceLeibnizCotensorMap i f).hom := by
  let fK := completeSegalSpaceCotensorMap K f
  let g := completeSegalSpaceCotensorRestriction i Y
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  let : HasLimit (cospan fK g ⋙ I) :=
    hasLimit_of_iso (cospanCompIso I fK g).symm
  let := createsPullbackOfReedyFibration fK g (isReedyFibration_ihom_verticallyDiscrete_map hf K)
  let : PreservesLimit (cospan fK g) I := inferInstance
  let P : MonoidalClosed.internalHom.PullbackObjObj (verticallyDiscrete.map i) f.hom :=
    { pt := I.obj (pullback fK g)
      fst := I.map (pullback.fst fK g)
      snd := I.map (pullback.snd fK g)
      isPullback := I.map_isPullback (IsPullback.of_hasPullback fK g)
      π := (completeSegalSpaceLeibnizCotensorMap i f).hom
      π_fst := by
        change I.map (completeSegalSpaceLeibnizCotensorMap i f) ≫ I.map (pullback.fst fK g) =
          I.map (completeSegalSpaceCotensorRestriction i X)
        rw [← I.map_comp, completeSegalSpaceLeibnizCotensorMap, pullback.lift_fst]
      π_snd := by
        change I.map (completeSegalSpaceLeibnizCotensorMap i f) ≫ I.map (pullback.snd fK g) =
          I.map (completeSegalSpaceCotensorMap L f)
        rw [← I.map_comp, completeSegalSpaceLeibnizCotensorMap, pullback.lift_snd] }
  exact isReedyFibration_verticallyDiscreteLeibnizCotensor i hf P

-- Fix the boundary of a 2-simplex and project a directed-triangle
-- factor over a walking arrow. Both legs are checked in the actual
-- Leibniz pullback, whose image in a simplicial representable is a pullback.
set_option backward.isDefEq.respectTransparency false in
example :
    let B := nerve (Fin 2)
    let A := nerve (Fin 3) ⨯ B
    let r : A ⟶ B := prod.snd
    let hr : SSet.quasicategoryIsofibrations r :=
      SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
        (SSet.quasicategoryIsofibrations_terminal_from (nerve (Fin 3)))
    letI : SSet.InnerFibration r := ((SSet.quasicategoryIsofibrations_iff r).1 hr).1
    let X := coherentNerveOnQCat.obj (⟨A, SSet.quasicategory_of_innerFibration r⟩ : SSet.QCat.{0})
    let Y := coherentNerveOnQCat.obj (⟨B, inferInstance⟩ : SSet.QCat.{0})
    let f : X ⟶ Y := ObjectProperty.homMk (coherentNerve.map r)
    let i := (SSet.boundary.{0} 2).ι
    let fK := completeSegalSpaceCotensorMap (∂Δ[2] : SSet.{0}) f
    let g := completeSegalSpaceCotensorRestriction i Y
    ∃ h : HasConicalPullback SSet.{0} fK g,
      letI : HasPullback fK g := h.toHasLimit
      let p := completeSegalSpaceLeibnizCotensorMap i f
      let H := eCoyoneda SSet.{0} Y
      IsReedyFibration p.hom ∧
        p ≫ pullback.fst fK g = completeSegalSpaceCotensorRestriction i X ∧
        p ≫ pullback.snd fK g = completeSegalSpaceCotensorMap (Δ[2] : SSet.{0}) f ∧
        IsPullback (H.map (pullback.fst fK g)) (H.map (pullback.snd fK g)) (H.map fK) (H.map g) := by
  intro B A r hr X Y f i fK g
  have hf : IsReedyFibration f.hom := by
    change IsReedyFibration (coherentNerve.map r)
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hr
  let h := hasConicalPullback_completeSegalSpaceLeibnizCotensor i hf
  refine ⟨h, ?_⟩
  let : HasConicalPullback SSet.{0} fK g := h
  exact ⟨isReedyFibration_completeSegalSpaceLeibnizCotensorMap i hf, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _, (eCoyoneda SSet.{0} Y).map_isPullback (IsPullback.of_hasPullback fK g)⟩

end LeanFormalizations.CompleteSegalSpaces
