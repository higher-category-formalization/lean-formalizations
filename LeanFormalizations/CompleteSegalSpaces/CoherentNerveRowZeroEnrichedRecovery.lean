module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveCosmologicalFunctor
public import LeanFormalizations.CompleteSegalSpaces.RowZeroCosmologicalFunctor

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# Simplicial hom recovery after taking coherent nerve and zero row

The canonical zero-row recovery isomorphism also identifies the action on
entire simplicial homs. This is a compatibility of the two functors of
Riehl–Verity, *Elements of ∞-Category Theory*, Proposition E.2.2.
-/

@[expose] public section

open CategoryTheory Category MonoidalCategory MonoidalClosed
open CategoryTheory.Enriched
open Limits (PreservesLimits)
open CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

local instance : PreservesLimits coherentNerve.{u} :=
  coherentNerveAdjunction.rightAdjoint_preservesLimits

local instance : PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveCompRowZeroIso_prodComparison (A B : SSet.{u}) :
    prodComparison (coherentNerve ⋙ rowZero) A B ≫
      (coherentNerveCompRowZeroIso.hom.app A ⊗ₘ coherentNerveCompRowZeroIso.hom.app B) =
        coherentNerveCompRowZeroIso.hom.app (A ⊗ B) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
      prodComparison_fst]
    exact coherentNerveCompRowZeroIso.hom.naturality (fst A B)
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
      prodComparison_snd]
    exact coherentNerveCompRowZeroIso.hom.naturality (snd A B)

set_option backward.isDefEq.respectTransparency false in
/-- Taking coherent nerve and then zero row intertwines the exponential hom
map with the canonical recovery isomorphisms at both endpoints. -/
theorem coherentNerveSimplicialHomMap_comp_rowZero (A B : SSet.{u}) :
    coherentNerveSimplicialHomMap A B ≫
      rowZeroSimplicialHomMap (coherentNerve.obj A) (coherentNerve.obj B) ≫
      (ihom (rowZero.obj (coherentNerve.obj A))).map (coherentNerveCompRowZeroIso.hom.app B) =
      (pre (coherentNerveCompRowZeroIso.hom.app A)).app B := by
  let N := coherentNerve.{u}
  let R := rowZero.{u}
  let F := N ⋙ R
  let H := (ihom A).obj B
  let e := coherentNerveCompRowZeroIso.{u}
  let p := (expComparison N A).app B
  let q := (expComparison R (N.obj A)).app (N.obj B)
  let ev := (ihom.ev A).app B
  have hp : inv (prodComparison R (N.obj A) (N.obj H)) ≫ R.map (inv (prodComparison N A H)) =
      inv (prodComparison F A H) := by
    apply IsIso.eq_inv_of_inv_hom_id
    rw [Category.assoc, prodComparison_comp N R, ← R.map_comp_assoc, IsIso.inv_hom_id,
      R.map_id, Category.id_comp, IsIso.inv_hom_id]
  have ht : (F.obj A ◁ e.inv.app H) ≫ inv (prodComparison F A H) ≫ e.hom.app (A ⊗ H) =
      e.hom.app A ▷ H := by
    rw [← coherentNerveCompRowZeroIso_prodComparison, IsIso.inv_hom_id_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, e.inv_hom_id_app, tensorHom_id]
    rfl
  apply (uncurry_injective (A := F.obj A))
  change uncurry ((e.inv.app H ≫ R.map p) ≫ q ≫ (ihom (F.obj A)).map (e.hom.app B)) =
    uncurry ((pre (e.hom.app A)).app B)
  rw [← Category.assoc _ q, uncurry_natural_right, Category.assoc, uncurry_natural_left,
    uncurry_natural_left, uncurry_expComparison, uncurry_pre]
  change (F.obj A ◁ e.inv.app H) ≫ (F.obj A ◁ R.map p ≫ inv (prodComparison R _ _) ≫
     R.map ((ihom.ev (N.obj A)).app (N.obj B))) ≫ e.hom.app B = (e.hom.app A ▷ H) ≫ ev
  have hq : R.obj (N.obj A) ◁ R.map p ≫ inv (prodComparison R _ _) ≫
      R.map ((ihom.ev (N.obj A)).app (N.obj B)) =
    inv (prodComparison F A H) ≫ F.map ev := by
    rw [← prodComparison_inv_natural_whiskerLeft_assoc R p, ← R.map_comp, expComparison_ev,
      R.map_comp, ← Category.assoc]
    change (inv (prodComparison R (N.obj A) (N.obj H)) ≫ R.map (inv (prodComparison N A H))) ≫
      F.map ev = _
    rw [hp]
  change (F.obj A ◁ e.inv.app H) ≫ (R.obj (N.obj A) ◁ R.map p ≫ inv (prodComparison R _ _) ≫
    R.map ((ihom.ev (N.obj A)).app (N.obj B))) ≫ e.hom.app B = _
  rw [hq]
  change (F.obj A ◁ e.inv.app H) ≫ (inv (prodComparison F A H) ≫ F.map ev) ≫ e.hom.app B = _
  have hn : F.map ev ≫ e.hom.app B = e.hom.app (A ⊗ H) ≫ ev := e.hom.naturality ev
  rw [Category.assoc, hn]
  simpa only [Category.assoc] using congrArg (· ≫ ev) ht

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_coherentNerveSimplicialHomMap_comp_rowZero (A B : SSet.{u}) :
    IsIso (coherentNerveSimplicialHomMap A B ≫
      rowZeroSimplicialHomMap (coherentNerve.obj A) (coherentNerve.obj B)) := by
  let U := rowZero.obj (coherentNerve.obj A)
  let v := (ihom U).map (coherentNerveCompRowZeroIso.hom.app B)
  let m := coherentNerveSimplicialHomMap A B ≫
    rowZeroSimplicialHomMap (coherentNerve.obj A) (coherentNerve.obj B)
  let : IsIso v := Functor.map_isIso _ _
  let : IsIso (m ≫ v) := by
    have h : m ≫ v = (pre (coherentNerveCompRowZeroIso.hom.app A)).app B := by
      simpa only [m, v, Category.assoc] using coherentNerveSimplicialHomMap_comp_rowZero A B
    rw [h]
    change IsIso ((internalHom.map (coherentNerveCompRowZeroIso.hom.app A).op).app B)
    infer_instance
  exact IsIso.of_isIso_comp_right m v

-- Use the same native quasicategory enrichment as the two model functors.
local instance (priority := high + 1) recoveryQCatEnrichedCategory :
    EnrichedCategory SSet.{u} SSet.QCat.{u} :=
  nativeNerveQCatEnrichedCategory

set_option backward.isDefEq.respectTransparency false in
/-- On native quasicategory homs, postcomposition with recovery at the target
agrees with precomposition with recovery at the source. -/
theorem coherentNerveRowZero_native_hom_recovery (A B : SSet.QCat.{u}) :
    let F := coherentNerveNativeEnrichedFunctor.comp SSet.{u} rowZeroNativeEnrichedFunctor
    F.map A B ≫ (ihom (F.obj A).obj).map (coherentNerveOnQCatCompRowZeroIso.hom.app B).hom =
      (pre (coherentNerveOnQCatCompRowZeroIso.hom.app A).hom).app B.obj :=
  coherentNerveSimplicialHomMap_comp_rowZero A.obj B.obj

set_option backward.isDefEq.respectTransparency false in
/-- The composite of the two native model functors is an isomorphism on every
simplicial hom. -/
theorem isIso_coherentNerveRowZero_native_hom (A B : SSet.QCat.{u}) :
    IsIso ((coherentNerveNativeEnrichedFunctor.comp SSet.{u} rowZeroNativeEnrichedFunctor).map A B) :=
  isIso_coherentNerveSimplicialHomMap_comp_rowZero A.obj B.obj

-- Use the walking arrow itself as the parameter and recover the full
-- varying family from the native composite, including its nonidentity edge.
set_option backward.isDefEq.respectTransparency false in
example :
    let A : SSet.QCat.{0} := ⟨nerve (ULift.{0} (Fin 2)), inferInstance⟩
    let W := (Δ[1] : SSet.{0})
    let F := coherentNerveNativeEnrichedFunctor.comp SSet.{0} rowZeroNativeEnrichedFunctor
    let v : W ⟶ (ihom A.obj).obj A.obj := curry (snd A.obj W ≫ (SSet.stdSimplex.isoNerve.{0} 1).hom)
    uncurry (v ≫ F.map A A ≫ (ihom (F.obj A).obj).map (coherentNerveOnQCatCompRowZeroIso.hom.app A).hom) =
      snd (F.obj A).obj W ≫ (SSet.stdSimplex.isoNerve.{0} 1).hom := by
  intro A W F v
  rw [coherentNerveRowZero_native_hom_recovery]
  let e : (F.obj A).obj ⟶ A.obj := (coherentNerveOnQCatCompRowZeroIso.hom.app A).hom
  change uncurry (v ≫ (pre e).app A.obj) = _
  rw [uncurry_pre_app]
  change e ▷ W ≫
      uncurry (curry (snd A.obj W ≫ (SSet.stdSimplex.isoNerve.{0} 1).hom)) = _
  rw [uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]

end LeanFormalizations.CompleteSegalSpaces
