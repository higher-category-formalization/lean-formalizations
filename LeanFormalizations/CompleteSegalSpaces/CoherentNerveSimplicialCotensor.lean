module

public import LeanFormalizations.CompleteSegalSpaces.ModelEnrichedComparison
public import LeanFormalizations.CompleteSegalSpaces.ModelCotensorComparison

import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The simplicial cotensor of a coherent nerve

The coherent nerve carries the evaluation of the quasicategory exponential
to the evaluation of a simplicial cotensor in complete Segal spaces.
For every complete Segal space source, the canonical comparison commutes
with the actual realization–nerve mapping comparison. This proves the
cotensor preservation used in Riehl–Verity, *Elements of ∞-Category
Theory*, A.4.6 and E.2.2(ii).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory
open LeanFormalizations.InfinityCosmos
open scoped Simplicial

universe u

namespace LeanFormalizations

private theorem sSet_sHomComp_eq_comp (X Y Z : SSet.{u}) :
    sHomComp X Y Z = MonoidalClosed.comp X Y Z := by
  let c : (ihom X).obj Y ⊗ (ihom Y).obj Z ⟶ (ihom X).obj Z := sHomComp X Y Z
  change c = MonoidalClosed.comp X Y Z
  apply uncurry_injective
  rw [comp_eq, uncurry_curry, compTranspose_eq]
  ext d x
  rcases x with ⟨a, f, g⟩
  rfl

/-- The cotensor comparison formed with the cartesian closed enriched
composition is an isomorphism. -/
theorem isIso_cartesianCotensorComparison (K X A : SSet.{u}) :
    IsIso (curry ((β_ K ((ihom X).obj ((ihom K).obj A))).hom ≫
      (ihom X).obj ((ihom K).obj A) ◁ exponentialCotensorEval K A ≫
        MonoidalClosed.comp X ((ihom K).obj A) A)) := by
  rw [← sSet_sHomComp_eq_comp]
  exact isIso_exponentialCotensorComparison K X A

namespace CompleteSegalSpaces

open CartesianMonoidalCategory (fst snd prodComparison)
open scoped LeanFormalizations.CompleteSegalSpaces

local instance : Limits.PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

set_option backward.isDefEq.respectTransparency false in
private theorem evaluation_comp_mappingSpaceIso
    (X : SimplicialObject SSet.{u}) (T A K : SSet.{u}) (v : K ⟶ (ihom T).obj A) :
    rowZero.obj ((ihom X).obj (coherentNerve.obj T)) ◁
        (v ≫ coherentNerveSimplicialHomMap T A) ≫
      inv (prodComparison rowZero ((ihom X).obj (coherentNerve.obj T))
        ((ihom (coherentNerve.obj T)).obj (coherentNerve.obj A))) ≫
      rowZero.map (MonoidalClosed.comp X (coherentNerve.obj T) (coherentNerve.obj A)) ≫
      (coherentNerveMappingSpaceIso X).hom.app A =
    ((coherentNerveMappingSpaceIso X).hom.app T ⊗ₘ v) ≫
      MonoidalClosed.comp (coherentNerveRealization.obj X) T A := by
  let N := coherentNerve.{u}
  let R := coherentNerveRealization.{u}
  let e := coherentNerveMappingSpaceIso X
  let n := coherentNerveSimplicialHomMap T A
  let p := inv (prodComparison rowZero ((ihom X).obj (N.obj T))
    ((ihom (N.obj T)).obj (N.obj A)))
  let c := rowZero.map (MonoidalClosed.comp X (N.obj T) (N.obj A))
  have hn : (e.inv.app T ⊗ₘ n) ≫ p ≫ c = MonoidalClosed.comp (R.obj X) T A ≫ e.inv.app A :=
    coherentNerveMappingSpaceIso_inv_enriched_natural_target X T A
  calc
    _ = (e.hom.app T ⊗ₘ v) ≫ (((e.inv.app T ⊗ₘ n) ≫ p ≫ c) ≫ e.hom.app A) := by
      change _ ◁ (v ≫ n) ≫ p ≫ c ≫ e.hom.app A = _
      simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, id_tensorHom]
      rfl
    _ = _ := by
      rw [hn, Category.assoc (MonoidalClosed.comp (R.obj X) T A),
        Iso.inv_hom_id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation of a quasicategory cotensor, carried to the complete Segal
space category by the actual simplicial coherent nerve. -/
noncomputable def coherentNerveOnQCatCotensorEval (K : SSet.{u}) (A : SSet.QCat.{u}) :
    K ⟶ sHom (coherentNerveOnQCat.obj ((quasicategoryCotensorFunctor K).obj A))
      (coherentNerveOnQCat.obj A) :=
  exponentialCotensorEval K A.obj ≫
    coherentNerveOnQCatEnrichedFunctor.map ((quasicategoryCotensorFunctor K).obj A) A

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison defined by nerve evaluation becomes the exponential
cotensor comparison under the realization–nerve mapping-space isomorphism. -/
theorem coherentNerveOnQCatCotensorComparison_commutes (K : SSet.{u})
    (A : SSet.QCat.{u}) (X : CompleteSegalSpace.{u}) :
    let R := coherentNerveRealization.{u}
    let e := coherentNerveMappingSpaceIso X.obj
    let T := (ihom K).obj A.obj
    let v : K ⟶ (ihom T).obj A.obj := exponentialCotensorEval K A.obj
    cotensorComparison (coherentNerveOnQCatCotensorEval K A) X ≫
        (ihom K).map (e.hom.app A.obj) =
      e.hom.app T ≫
        curry ((β_ K ((ihom (R.obj X.obj)).obj T)).hom ≫
          (ihom (R.obj X.obj)).obj T ◁ v ≫ MonoidalClosed.comp (R.obj X.obj) T A.obj) := by
  intro R e T v
  let N := coherentNerve.{u}
  let H := rowZero.obj ((ihom X.obj).obj (N.obj T))
  let p := inv (prodComparison rowZero ((ihom X.obj).obj (N.obj T)) ((ihom (N.obj T)).obj (N.obj A.obj)))
  let c := rowZero.map (MonoidalClosed.comp X.obj (N.obj T) (N.obj A.obj))
  let d : K ⊗ H ⟶ rowZero.obj ((ihom X.obj).obj (N.obj A.obj)) :=
    (β_ K H).hom ≫ H ◁ (v ≫ coherentNerveSimplicialHomMap T A.obj) ≫ p ≫ c
  let G := (ihom (R.obj X.obj)).obj T
  let b : K ⊗ G ⟶ (ihom (R.obj X.obj)).obj A.obj :=
    (β_ K G).hom ≫ G ◁ v ≫ MonoidalClosed.comp (R.obj X.obj) T A.obj
  let f : rowZero.obj ((ihom X.obj).obj (N.obj A.obj)) ⟶ (ihom (R.obj X.obj)).obj A.obj :=
    e.hom.app A.obj
  let g : H ⟶ G := e.hom.app T
  change curry d ≫ (ihom K).map f = g ≫ curry b
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry]
  dsimp only [d, b, f, g]
  simp only [Category.assoc]
  have h := evaluation_comp_mappingSpaceIso X.obj T A.obj K v
  change H ◁ (v ≫ coherentNerveSimplicialHomMap T A.obj) ≫ p ≫ c ≫ e.hom.app A.obj =
    (e.hom.app T ⊗ₘ v) ≫ MonoidalClosed.comp (R.obj X.obj) T A.obj at h
  rw [h, BraidedCategory.braiding_naturality_right_assoc, ← tensorHom_def_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The coherent nerve of the quasicategory cotensor represents the actual
simplicial cotensor of the nerve, against every complete Segal space. -/
noncomputable def coherentNerveOnQCatSimplicialCotensor (K : SSet.{u}) (A : SSet.QCat.{u}) :
    SimplicialCotensor K (coherentNerveOnQCat.obj A) where
  obj := coherentNerveOnQCat.obj ((quasicategoryCotensorFunctor K).obj A)
  eval := coherentNerveOnQCatCotensorEval K A
  isIso_comparison X := by
    let e := coherentNerveMappingSpaceIso X.obj
    let f := cotensorComparison (coherentNerveOnQCatCotensorEval K A) X
    let g := (ihom K).map (e.hom.app A.obj)
    have : IsIso (f ≫ g) := by
      let := isIso_cartesianCotensorComparison K (coherentNerveRealization.obj X.obj) A.obj
      change IsIso (cotensorComparison (coherentNerveOnQCatCotensorEval K A) X ≫
        (ihom K).map (e.hom.app A.obj))
      rw [coherentNerveOnQCatCotensorComparison_commutes K A X]
      infer_instance
    exact IsIso.of_isIso_comp_right f g

-- Use a constant discrete CSS as a test object and the walking arrow as the
-- weight. Evaluating the family corresponding to the identity edge recovers
-- the varying parameter, using the actual cotensor evaluation of the nerve.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (Δ[1] : SSet.{u})
    let P := (Δ[0] : SSet.{u})
    let A : SSet.QCat.{u} := ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩
    let X : CompleteSegalSpace.{u} :=
      ⟨constantDiscrete (ULift.{u} Bool), isCompleteSegalSpaceSpec_constantDiscrete _⟩
    let Q := (ihom K).obj A.obj
    let a := SSet.stdSimplex.isoNerve.{u} 1
    let w : P ⟶ Q := curry (fst K P ≫ a.hom)
    let T := coherentNerveOnQCatSimplicialCotensor K A
    IsIso (cotensorComparison T.eval X) ∧
      (w ⊗ₘ 𝟙 K) ≫ uncurry (T.eval ≫ coherentNerveSimplicialHomRetraction Q A.obj) =
        snd P K ≫ a.hom := by
  intro K P A X Q a w T
  refine ⟨T.isIso_comparison X, ?_⟩
  let v : K ⟶ (ihom Q).obj A.obj := exponentialCotensorEval K A.obj
  change (w ⊗ₘ 𝟙 K) ≫ uncurry (v ≫ coherentNerveSimplicialHomMap Q A.obj ≫
    coherentNerveSimplicialHomRetraction Q A.obj) = _
  rw [coherentNerveSimplicialHomMap_comp_retraction, Category.comp_id]
  change (w ⊗ₘ 𝟙 K) ≫ uncurry (curry ((β_ Q K).hom ≫ (ihom.ev K).app A.obj)) = _
  rw [uncurry_curry, tensorHom_id, BraidedCategory.braiding_naturality_left_assoc,
    ← uncurry_eq]
  change (β_ P K).hom ≫ uncurry (curry (fst K P ≫ a.hom)) = _
  rw [uncurry_curry, CartesianMonoidalCategory.braiding_hom_fst_assoc]

end CompleteSegalSpaces
end LeanFormalizations
