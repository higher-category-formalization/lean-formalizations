module

public import LeanFormalizations.Quasicategories.FilteredRightFibrationInitialFiber
public import LeanFormalizations.Quasicategories.KappaRightExact
public import LeanFormalizations.Quasicategories.RightMappingSpaces

import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Right exact maps and mapping spaces from initial vertices

The fiber of the pulled-back point overcategory along a source vertex is
the right mapping simplicial set from its image to the target vertex.
For a κ-right exact map and an initial source vertex, this fiber is
contractible. This is the mapping-space step in HTT Lemma 5.3.2.7.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

private theorem pointOvercategoryPullbackVertexFiber_isPullback {C D : SSet.{u}} (f : C ⟶ D)
    (x : C _⦋0⦌) (y : D _⦋0⦌) :
    let q := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
    let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
    IsPullback (pullback.fst (pullback.fst f q) a ≫ pullback.snd f q)
      (pullback.snd (pullback.fst f q) a) q (SSet.const (f.app (op ⦋0⦌) x)) := by
  let q := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  simpa only [a, SSet.const_comp] using
    (IsPullback.of_hasPullback (pullback.fst f q) a).paste_horiz
      (IsPullback.of_hasPullback f q).flip

/-- Pasting the two actual pullbacks identifies the vertex fiber of the
pulled-back overcategory with the right mapping space at the image vertex. -/
noncomputable def pointOvercategoryPullbackVertexFiberIso {C D : SSet.{u}} (f : C ⟶ D)
    (x : C _⦋0⦌) (y : D _⦋0⦌) :
    let q := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
    pullback (pullback.fst f q) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≅
      rightMappingSpace (f.app (op ⦋0⦌) x) y :=
  (pointOvercategoryPullbackVertexFiber_isPullback f x y).isoPullback

/-- The comparison preserves the projection to the point overcategory. -/
@[reassoc]
theorem pointOvercategoryPullbackVertexFiberIso_fst {C D : SSet.{u}} (f : C ⟶ D)
    (x : C _⦋0⦌) (y : D _⦋0⦌) :
    let q := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
    let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
    (pointOvercategoryPullbackVertexFiberIso f x y).hom ≫
        pullback.fst q (SSet.const (f.app (op ⦋0⦌) x)) =
      pullback.fst (pullback.fst f q) a ≫ pullback.snd f q :=
  (pointOvercategoryPullbackVertexFiber_isPullback f x y).isoPullback_hom_fst

/-- The comparison preserves the projection to the point. -/
@[reassoc]
theorem pointOvercategoryPullbackVertexFiberIso_snd {C D : SSet.{u}} (f : C ⟶ D)
    (x : C _⦋0⦌) (y : D _⦋0⦌) :
    let q := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
    let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
    (pointOvercategoryPullbackVertexFiberIso f x y).hom ≫
        pullback.snd q (SSet.const (f.app (op ⦋0⦌) x)) =
      pullback.snd (pullback.fst f q) a :=
  (pointOvercategoryPullbackVertexFiber_isPullback f x y).isoPullback_hom_snd

/-- The right mapping space out of the image of an initial vertex under a
`κ`-right exact map has trivial Kan terminal projection. -/
theorem IsKappaRightExact.rlp_monomorphisms_rightMappingSpace_of_isInitial
    {C D : SSet.{u}} {f : C ⟶ D} {κ : Cardinal.{v}} (hf : IsKappaRightExact f κ)
    (x : C _⦋0⦌) (hx : IsInitial C x) (y : D _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace (f.app (op ⦋0⦌) x) y)) := by
  have : D.Quasicategory := hf.targetQuasicategory
  let q := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  have hq : rightFibrations q := rightFibrations_leftJoinExtensionsProjection _
  have h := rlp_monomorphisms_initialFiber_of_isKappaFiltered (pullback.fst f q)
    (rightFibrations.pullback_fst f q hq) (hf.pointOvercategoryPullback y) x hx
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (pointOvercategoryPullbackVertexFiberIso f x y) (Iso.refl _)
      (terminalIsTerminal.hom_ext _ _))).1 h

end LeanFormalizations.Quasicategories
