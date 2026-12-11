module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalSimplicialCotensor
public import LeanFormalizations.CompleteSegalSpaces.RowZeroEnrichedFunctor
public import LeanFormalizations.CompleteSegalSpaces.ModelCotensorComparison

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveSimplicialCotensor
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Zero row preserves simplicial cotensors

Under the canonical zero-row cotensor isomorphism, the enriched zero-row
functor carries the evaluation of a complete Segal cotensor to the
exponential evaluation of its quasicategory. This identifies the
evaluation-induced comparison and proves preservation of cotensors in
Riehl–Verity, *Elements of ∞-Category Theory*, A.4.6 and E.2.2(i).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory
open CartesianMonoidalCategory (fst snd lift prodComparison)
open LeanFormalizations.InfinityCosmos
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

local instance : Limits.PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

/-- The image of the ambient cotensor is canonically the exponential
cotensor of the zero-row quasicategory. -/
noncomputable def rowZeroOnCompleteSegalSpacesCotensorIso
    (K : SSet.{u}) (A : CompleteSegalSpace.{u}) :
    rowZeroOnCompleteSegalSpaces.obj (completeSegalSpaceCotensorObj K A) ≅
      (quasicategoryCotensorFunctor K).obj (rowZeroOnCompleteSegalSpaces.obj A) :=
  ObjectProperty.isoMk SSet.Quasicategory
    ((rowZeroVerticallyDiscreteCotensorIso K).app A.obj)

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_pre_cotensorEval (K V H : SSet.{u}) (e : H ⟶ (ihom K).obj V) :
    uncurry (exponentialCotensorEval K V ≫ (pre e).app V) =
      (β_ H K).hom ≫ uncurry e := by
  let U := (ihom K).obj V
  let ev : U ⊗ K ⟶ V := (β_ U K).hom ≫ (ihom.ev K).app V
  change uncurry (curry ev ≫ (pre e).app V) = _
  have h : curry ev ≫ (pre e).app V = curry (e ▷ K ≫ ev) := curry_pre_app e ev
  rw [h, uncurry_curry]
  change e ▷ K ≫ (β_ U K).hom ≫ (ihom.ev K).app V = _
  rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem verticallyDiscrete_braiding_comparison (H K : SSet.{u}) :
    verticallyDiscrete.map (β_ H K).hom ≫ prodComparison verticallyDiscrete K H =
      prodComparison verticallyDiscrete H K ≫
        (β_ (verticallyDiscrete.obj H) (verticallyDiscrete.obj K)).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
      CartesianMonoidalCategory.prodComparison_snd, CartesianMonoidalCategory.braiding_hom_fst,
      ← Functor.map_comp]
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
      CartesianMonoidalCategory.prodComparison_snd, CartesianMonoidalCategory.braiding_hom_snd,
      ← Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The actual enriched image of the complete Segal cotensor evaluation is
the exponential evaluation transported along the canonical zero-row isomorphism. -/
theorem rowZeroOnCompleteSegalSpacesCotensorEval_eq
    (K : SSet.{u}) (A : CompleteSegalSpace.{u}) :
    completeSegalSpaceCotensorEval K A ≫
        rowZeroOnCompleteSegalSpacesEnrichedFunctor.map (completeSegalSpaceCotensorObj K A) A =
      exponentialCotensorEval K (rowZero.obj A.obj) ≫
        (pre (rowZeroOnCompleteSegalSpacesCotensorIso K A).hom.hom).app (rowZero.obj A.obj) := by
  let D := verticallyDiscrete.obj K
  let T := (ihom D).obj A.obj
  let H := rowZero.obj T
  let P := (ihom T).obj A.obj
  let a := verticallyDiscreteAdjRowZero.{u}
  let e := (rowZeroVerticallyDiscreteCotensorIso K).hom.app A.obj
  let v : D ⟶ P := curry ((β_ T D).hom ≫ (ihom.ev D).app A.obj)
  let w := a.homEquiv K P v
  change w ≫ (expComparison rowZero T).app A.obj =
    exponentialCotensorEval K (rowZero.obj A.obj) ≫ (pre e).app (rowZero.obj A.obj)
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_expComparison, uncurry_pre_cotensorEval]
  have hMate : uncurry e = a.homEquiv (K ⊗ H) A.obj
      (prodComparison verticallyDiscrete K H ≫ D ◁ a.counit.app T ≫ (ihom.ev D).app A.obj) := by
    have h := rowZeroVerticallyDiscreteCotensorIso_uncurry K H A.obj (𝟙 H)
    rw [Category.id_comp] at h
    rw [← uncurry_eq, ← a.homEquiv_symm_id T]
    exact h
  have hBraid : (β_ (verticallyDiscrete.obj H) D).hom ≫ D ◁ a.counit.app T ≫ (ihom.ev D).app A.obj =
      a.counit.app T ▷ D ≫ (β_ T D).hom ≫ (ihom.ev D).app A.obj :=
    (BraidedCategory.braiding_naturality_left_assoc (a.counit.app T) D _).symm
  have hPair : prodComparison verticallyDiscrete H K ≫ (a.counit.app T ⊗ₘ v) =
      lift (verticallyDiscrete.map (fst H K) ≫ a.counit.app T)
        (verticallyDiscrete.map (snd H K) ≫ v) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
        CartesianMonoidalCategory.prodComparison_fst, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
        CartesianMonoidalCategory.prodComparison_snd, CartesianMonoidalCategory.lift_snd]
  have hId : a.homEquiv H T (a.counit.app T) = 𝟙 H := by
    rw [← a.homEquiv_symm_id T, Equiv.apply_symm_apply]
  symm
  calc
    _ = a.homEquiv (H ⊗ K) A.obj
        (prodComparison verticallyDiscrete H K ≫ (a.counit.app T ⊗ₘ v) ≫ (ihom.ev T).app A.obj) := by
      rw [hMate, ← a.homEquiv_naturality_left]
      apply congrArg (a.homEquiv (H ⊗ K) A.obj)
      rw [← Category.assoc (verticallyDiscrete.map (β_ H K).hom), verticallyDiscrete_braiding_comparison,
        Category.assoc, hBraid, tensorHom_def_assoc]
      change _ = prodComparison verticallyDiscrete H K ≫
        a.counit.app T ▷ D ≫ T ◁ v ≫ (ihom.ev T).app A.obj
      rw [← uncurry_eq, uncurry_curry]
    _ = _ := by
      rw [← Category.assoc, hPair, a.homEquiv_naturality_right, rowZero_homEquiv_lift,
        a.homEquiv_naturality_left, a.homEquiv_naturality_left]
      change (lift (fst H K ≫ a.homEquiv H T (a.counit.app T)) (snd H K ≫ w) ≫
        inv (prodComparison rowZero T P)) ≫ rowZero.map ((ihom.ev T).app A.obj) = _
      rw [hId, Category.comp_id, Category.assoc]
      congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem cotensorComparison_preIso (K : SSet.{u}) (X T U A : SSet.QCat.{u})
    (e : T ≅ U) (v : K ⟶ sHom U A) :
    cotensorComparison (v ≫ (pre e.hom.hom).app A.obj) X =
      (ihom X.obj).map e.hom.hom ≫ cotensorComparison v X := by
  let E : T.obj ≅ U.obj := (ObjectProperty.ι SSet.Quasicategory).mapIso e
  let F := ihom X.obj
  let S := F.obj T.obj
  let W := F.obj U.obj
  let P := (ihom U.obj).obj A.obj
  let f := F.map E.hom
  let g := F.map E.inv
  have hf : f ≫ g = 𝟙 S := (F.mapIso E).hom_inv_id
  have hComp : S ◁ (pre E.hom).app A.obj ≫ MonoidalClosed.comp X.obj T.obj A.obj =
      f ▷ P ≫ MonoidalClosed.comp X.obj U.obj A.obj := by
    have h := eHom_whisker_cancel_inv SSet.{u} (X := X.obj) (Z := A.obj) E
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
      enrichedOrdinaryCategorySelf_eHomWhiskerRight] at h
    change g ▷ P ≫ S ◁ (pre E.hom).app A.obj ≫ MonoidalClosed.comp X.obj T.obj A.obj =
      MonoidalClosed.comp X.obj U.obj A.obj at h
    have h' := congrArg (fun k => f ▷ P ≫ k) h
    simp only [← comp_whiskerRight_assoc, hf] at h'
    exact h'
  apply uncurry_injective
  change uncurry (curry ((β_ K S).hom ≫ S ◁ (v ≫ (pre E.hom).app A.obj) ≫
      MonoidalClosed.comp X.obj T.obj A.obj)) =
    uncurry (f ≫ curry ((β_ K W).hom ≫ W ◁ v ≫ MonoidalClosed.comp X.obj U.obj A.obj))
  rw [uncurry_curry, uncurry_natural_left, uncurry_curry, whiskerLeft_comp_assoc, hComp]
  have hSwap : S ◁ v ≫ f ▷ P ≫ MonoidalClosed.comp X.obj U.obj A.obj =
      f ▷ K ≫ W ◁ v ≫ MonoidalClosed.comp X.obj U.obj A.obj :=
    whisker_exchange_assoc f (show K ⟶ P from v) _
  rw [hSwap]
  exact (BraidedCategory.braiding_naturality_right_assoc K f
    (W ◁ v ≫ MonoidalClosed.comp X.obj U.obj A.obj)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Applying the enriched zero-row functor to a complete Segal simplicial
cotensor and its evaluation gives a simplicial cotensor of quasicategories. -/
noncomputable def rowZeroOnCompleteSegalSpacesSimplicialCotensor
    (K : SSet.{u}) (A : CompleteSegalSpace.{u}) :
    SimplicialCotensor K (rowZeroOnCompleteSegalSpaces.obj A) where
  obj := rowZeroOnCompleteSegalSpaces.obj (completeSegalSpaceCotensorObj K A)
  eval := completeSegalSpaceCotensorEval K A ≫
    rowZeroOnCompleteSegalSpacesEnrichedFunctor.map (completeSegalSpaceCotensorObj K A) A
  isIso_comparison X := by
    let B := rowZeroOnCompleteSegalSpaces.obj A
    let T := rowZeroOnCompleteSegalSpaces.obj (completeSegalSpaceCotensorObj K A)
    let U := (quasicategoryCotensorFunctor K).obj B
    let e : T ≅ U := rowZeroOnCompleteSegalSpacesCotensorIso K A
    let v : K ⟶ sHom U B := exponentialCotensorEval K B.obj
    let w : K ⟶ sHom T B := completeSegalSpaceCotensorEval K A ≫
      rowZeroOnCompleteSegalSpacesEnrichedFunctor.map (completeSegalSpaceCotensorObj K A) A
    change IsIso (cotensorComparison w X)
    have hv : IsIso (cotensorComparison v X) :=
      LeanFormalizations.isIso_cartesianCotensorComparison K X.obj B.obj
    have hw : w = v ≫ (pre e.hom.hom).app B.obj :=
      rowZeroOnCompleteSegalSpacesCotensorEval_eq K A
    rw [hw, cotensorComparison_preIso K X T U B e v]
    let i := (ihom X.obj).mapIso ((ObjectProperty.ι SSet.Quasicategory).mapIso e)
    change IsIso (i.hom ≫ cotensorComparison v X)
    infer_instance

-- The family tracing the walking arrow can be transported back to the
-- image cotensor and recovered by its actual evaluation.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (Δ[1] : SSet.{u})
    let P := (Δ[0] : SSet.{u})
    let B : SSet.QCat.{u} := ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩
    let A := coherentNerveOnQCat.obj B
    let z : K ⟶ rowZero.obj A.obj :=
      (SSet.stdSimplex.isoNerve.{u} 1).hom ≫ (coherentNerveOnQCatCompRowZeroIso.app B).inv.hom
    let q : P ⟶ (ihom K).obj (rowZero.obj A.obj) := curry (fst K P ≫ z)
    let w := q ≫ (rowZeroVerticallyDiscreteCotensorIso K).inv.app A.obj
    let T := rowZeroOnCompleteSegalSpacesSimplicialCotensor K A
    IsIso (cotensorComparison T.eval B) ∧
      (w ⊗ₘ 𝟙 K) ≫ uncurry T.eval = snd P K ≫ z := by
  intro K P B A z q w T
  refine ⟨T.isIso_comparison B, ?_⟩
  let e := (rowZeroVerticallyDiscreteCotensorIso K).app A.obj
  change (w ⊗ₘ 𝟙 K) ≫ uncurry (completeSegalSpaceCotensorEval K A ≫
    rowZeroOnCompleteSegalSpacesEnrichedFunctor.map (completeSegalSpaceCotensorObj K A) A) = _
  rw [rowZeroOnCompleteSegalSpacesCotensorEval_eq]
  change (w ⊗ₘ 𝟙 K) ≫ uncurry (exponentialCotensorEval K (rowZero.obj A.obj) ≫
    (pre e.hom).app (rowZero.obj A.obj)) = _
  rw [uncurry_pre_cotensorEval, tensorHom_id, BraidedCategory.braiding_naturality_left_assoc,
    ← uncurry_natural_left]
  change (β_ P K).hom ≫ uncurry ((q ≫ e.inv) ≫ e.hom) = _
  rw [Category.assoc, e.inv_hom_id]
  change (β_ P K).hom ≫ uncurry (q ≫ 𝟙 ((ihom K).obj (rowZero.obj A.obj))) = _
  rw [Category.comp_id]
  change (β_ P K).hom ≫ uncurry (curry (fst K P ≫ z)) = _
  rw [uncurry_curry, CartesianMonoidalCategory.braiding_hom_fst_assoc]

end LeanFormalizations.CompleteSegalSpaces
