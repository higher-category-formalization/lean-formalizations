module

public import RiehlVerity.InfinityCosmos.EnrichedExponentialTransposition
public import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos

/-!
# Exponentials of quasicategories

The native quasicategory ∞-cosmos has exponentials given by the chosen simplicial
cotensors. Their evaluation uses the projections of the chosen ordinary product,
and the induced simplicial comparisons are the transpositions of the ambient
internal-hom adjunction. Exponentiation preserves coherent isofibrations by the
cotensor theorem.

This supplies the quasicategory case of Riehl–Verity, *Elements of ∞-Category
Theory*, Definition 1.2.23 ([author PDF](https://math.jhu.edu/~eriehl/elements.pdf#page=39)).

The proofs use Mathlib's
[preserved product cones](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Preserves/Shapes/BinaryProducts.lean#L63-L70)
by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta),
[cartesian projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L283-L433)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz), and
[internal-hom adjunction and transposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L76-L269)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou
(copyright (c) 2020 Kim Morrison).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched MonoidalCategory MonoidalClosed SimplicialCategory
open CartesianMonoidalCategory (fst snd lift tensorProductIsBinaryProduct)
open SSet

universe u

namespace LeanFormalizations.InfinityCosmos.SimplicialExponential

noncomputable section

/-- The chosen quasicategory product, compared with the ambient simplicial tensor
by its two projections. -/
def quasicategoryProductIso (X B : QCat.{u}) : (X ⨯ B).obj ≅ X.obj ⊗ B.obj :=
  IsLimit.conePointUniqueUpToIso
    (isLimitOfHasBinaryProductOfPreservesLimit (ObjectProperty.ι Quasicategory) X B)
    (tensorProductIsBinaryProduct X.obj B.obj)

@[reassoc (attr := simp)]
theorem quasicategoryProductIso_hom_fst (X B : QCat.{u}) :
    (quasicategoryProductIso X B).hom ≫ fst X.obj B.obj = (prod.fst : X ⨯ B ⟶ X).hom := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitOfHasBinaryProductOfPreservesLimit (ObjectProperty.ι Quasicategory) X B)
    (tensorProductIsBinaryProduct X.obj B.obj) ⟨.left⟩

@[reassoc (attr := simp)]
theorem quasicategoryProductIso_hom_snd (X B : QCat.{u}) :
    (quasicategoryProductIso X B).hom ≫ snd X.obj B.obj = (prod.snd : X ⨯ B ⟶ B).hom := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitOfHasBinaryProductOfPreservesLimit (ObjectProperty.ι Quasicategory) X B)
    (tensorProductIsBinaryProduct X.obj B.obj) ⟨.right⟩

/-- Evaluation on the chosen simplicial cotensor, with the exponent on the right. -/
def quasicategoryEval (B D : QCat.{u}) :
    (SimplicialCotensor.quasicategory B.obj D).obj ⨯ B ⟶ D :=
  let E := (SimplicialCotensor.quasicategory B.obj D).obj
  ObjectProperty.homMk ((quasicategoryProductIso E B).hom ≫ (β_ E.obj B.obj).hom ≫ (ihom.ev B.obj).app D.obj)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeWhiskerLeft (A : QCat.{u}) {D E : QCat.{u}} (f : D ⟶ E) :
    eHomWhiskerLeft SSet.{u} A f = (ihom A.obj).map f.hom := by
  apply uncurry_injective
  rw [uncurry_ihom_map]
  ext n x
  rcases x with ⟨a, φ⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeWhiskerRight {A B : QCat.{u}} (f : A ⟶ B) (D : QCat.{u}) :
    eHomWhiskerRight SSet.{u} f D = (pre f.hom).app D.obj := by
  apply uncurry_injective
  rw [uncurry_pre]
  ext n x
  rcases x with ⟨a, φ⟩
  rfl

/-- The domain for uncurried evaluation, with the exponent moved to the left
of both the parameter object and the simplicial variable. -/
def quasicategoryComparisonDomainIso (X B : QCat.{u}) (W : SSet.{u}) :
    (X ⨯ B).obj ⊗ W ≅ B.obj ⊗ (X.obj ⊗ W) :=
  whiskerRightIso (quasicategoryProductIso X B ≪≫ β_ X.obj B.obj) W ≪≫ α_ B.obj X.obj W

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_fixedRight (X B E : QCat.{u}) {W : SSet.{u}} (g : W ⟶ sHom X E) :
    uncurry (g ≫ (SimplicialBinaryProduct.fixedRight quasicategoryInfinityCosmos B).map X E) ≫
        (quasicategoryProductIso E B).hom ≫ (β_ E.obj B.obj).hom =
      (quasicategoryComparisonDomainIso X B W).hom ≫ B.obj ◁ uncurry g := by
  let F : sHom X E ⟶ sHom (X ⨯ B) (E ⨯ B) :=
    (SimplicialBinaryProduct.fixedRight quasicategoryInfinityCosmos B).map X E
  let p : X ⨯ B ⟶ X := prod.fst
  let q : X ⨯ B ⟶ B := prod.snd
  let p' : E ⨯ B ⟶ E := prod.fst
  let q' : E ⨯ B ⟶ B := prod.snd
  let t := CartesianMonoidalCategory.toUnit W
  have h₁ : (g ≫ F) ≫ eHomWhiskerLeft SSet.{u} (X ⨯ B) p' =
      g ≫ eHomWhiskerRight SSet.{u} p E := by
    change (g ≫ lift (𝟙 _) _ ≫ SimplicialBinaryProduct.mapHom quasicategoryInfinityCosmos X B E B) ≫
      eHomWhiskerLeft SSet.{u} (X ⨯ B) p' = _
    simp [Category.assoc, p, p', SimplicialBinaryProduct.mapHom_fst]
  have h₂ : (g ≫ F) ≫ eHomWhiskerLeft SSet.{u} (X ⨯ B) q' =
      t ≫ eId SSet.{u} B ≫ eHomWhiskerRight SSet.{u} q B := by
    change (g ≫ lift (𝟙 _) _ ≫ SimplicialBinaryProduct.mapHom quasicategoryInfinityCosmos X B E B) ≫
      eHomWhiskerLeft SSet.{u} (X ⨯ B) q' = _
    simp [Category.assoc, q, q', t, SimplicialBinaryProduct.mapHom_snd]
  have hId : uncurry (eId SSet.{u} B) = fst B.obj (𝟙_ SSet.{u}) := by
    ext n x
    rcases x with ⟨b, z⟩
    rfl
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
      quasicategoryProductIso_hom_snd, CartesianMonoidalCategory.whiskerLeft_fst]
    change uncurry (g ≫ F) ≫ q'.hom = (quasicategoryComparisonDomainIso X B W).hom ≫ fst _ _
    rw [← uncurry_natural_right, ← nativeWhiskerLeft, h₂, nativeWhiskerRight,
      uncurry_natural_left, uncurry_pre_app, hId]
    simp [quasicategoryComparisonDomainIso, q, t, Category.assoc,
      CartesianMonoidalCategory.braiding_hom_fst,
      CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom_assoc]
  · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
      quasicategoryProductIso_hom_fst, CartesianMonoidalCategory.whiskerLeft_snd]
    change uncurry (g ≫ F) ≫ p'.hom =
      (quasicategoryComparisonDomainIso X B W).hom ≫ snd _ _ ≫ uncurry g
    rw [← uncurry_natural_right, ← nativeWhiskerLeft, h₁, nativeWhiskerRight, uncurry_pre_app]
    suffices h : p.hom ▷ W = (quasicategoryComparisonDomainIso X B W).hom ≫ snd _ _ by
      rw [h, Category.assoc]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [quasicategoryComparisonDomainIso, p, Category.assoc,
        CartesianMonoidalCategory.braiding_hom_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem uncurry_quasicategoryComparison (X B D : QCat.{u}) {W : SSet.{u}}
    (g : W ⟶ sHom X (SimplicialCotensor.quasicategory B.obj D).obj) :
    uncurry (g ≫ exponentialComparison quasicategoryInfinityCosmos (quasicategoryEval B D) X) =
      (quasicategoryComparisonDomainIso X B W).hom ≫ uncurry (uncurry g) := by
  let E := (SimplicialCotensor.quasicategory B.obj D).obj
  let F : sHom X E ⟶ sHom (X ⨯ B) (E ⨯ B) :=
    (SimplicialBinaryProduct.fixedRight quasicategoryInfinityCosmos B).map X E
  change uncurry (g ≫ F ≫ eHomWhiskerLeft SSet.{u} (X ⨯ B) (quasicategoryEval B D)) = _
  rw [← Category.assoc, nativeWhiskerLeft, uncurry_natural_right]
  change uncurry (g ≫ F) ≫ (quasicategoryProductIso E B).hom ≫ (β_ E.obj B.obj).hom ≫
    (ihom.ev B.obj).app D.obj = _
  simpa only [Category.assoc, uncurry_eq] using! congrArg
    (fun h ↦ h ≫ (ihom.ev B.obj).app D.obj) (uncurry_fixedRight X B E g)

set_option backward.isDefEq.respectTransparency false in
/-- The chosen simplicial cotensor by a quasicategory is its internal exponential
in the native quasicategory ∞-cosmos. -/
def quasicategory (B D : QCat.{u}) :
    SimplicialExponential quasicategoryInfinityCosmos B D where
  obj := (SimplicialCotensor.quasicategory B.obj D).obj
  eval := quasicategoryEval B D
  isIso_comparison X := by
    apply isIso_of_yoneda_map_bijective
    intro W
    let E := (SimplicialCotensor.quasicategory B.obj D).obj
    let equiv : (W ⟶ sHom X E) ≃ (W ⟶ sHom (X ⨯ B) D) :=
      ((ihom.adjunction X.obj).homEquiv W E.obj).symm.trans
        (((ihom.adjunction B.obj).homEquiv (X.obj ⊗ W) D.obj).symm.trans
          (((quasicategoryComparisonDomainIso X B W).symm.homCongr (Iso.refl D.obj)).trans
            ((ihom.adjunction (X ⨯ B).obj).homEquiv W D.obj)))
    have h : (fun g ↦ g ≫ exponentialComparison quasicategoryInfinityCosmos (quasicategoryEval B D) X) =
        equiv := by
      funext g
      apply uncurry_injective
      rw [uncurry_quasicategoryComparison]
      change _ = uncurry (curry ((quasicategoryComparisonDomainIso X B W).hom ≫
        uncurry (uncurry g) ≫ 𝟙 D.obj))
      rw [uncurry_curry, Category.comp_id]
    rw [h]
    exact equiv.bijective

/-- The exponential object is the object of the chosen simplicial cotensor. -/
theorem quasicategory_obj (B D : QCat.{u}) :
    (quasicategory B D).obj = (SimplicialCotensor.quasicategory B.obj D).obj := rfl

/-- Evaluation in the chosen product order uses the ambient counit after
comparison with the tensor and symmetry. -/
theorem quasicategory_eval_hom (B D : QCat.{u}) :
    (quasicategory B D).eval.hom =
      (quasicategoryProductIso (quasicategory B D).obj B).hom ≫
        (β_ (quasicategory B D).obj.obj B.obj).hom ≫ (ihom.ev B.obj).app D.obj := rfl

/-- The actual evaluation comparison is ambient transposition after reordering
the parameter and exponent. The identity holds for every simplicial variable. -/
theorem quasicategory_comparison_uncurry (X B D : QCat.{u}) {W : SSet.{u}}
    (g : W ⟶ sHom X (quasicategory B D).obj) :
    uncurry (g ≫ ((quasicategory B D).homIso X).hom) =
      (quasicategoryComparisonDomainIso X B W).hom ≫ uncurry (uncurry g) :=
  uncurry_quasicategoryComparison X B D g

set_option backward.isDefEq.respectTransparency false in
/-- The inverse transposition takes evaluation to the identity of the power. -/
theorem quasicategory_homEquiv_symm_eval (B D : QCat.{u}) :
    ((quasicategory B D).homEquiv (quasicategory B D).obj).symm (quasicategory B D).eval =
      𝟙 (quasicategory B D).obj := by
  symm
  apply ((quasicategory B D).eq_homEquiv_symm_iff _ _).mpr
  rw [prod.map_id_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem quasicategoryProductIso_natural {X Y : QCat.{u}} (B : QCat.{u}) (f : X ⟶ Y) :
    (prod.map f (𝟙 B)).hom ≫ (quasicategoryProductIso Y B).hom =
      (quasicategoryProductIso X B).hom ≫ f.hom ▷ B.obj := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, quasicategoryProductIso_hom_fst,
      CartesianMonoidalCategory.whiskerRight_fst, quasicategoryProductIso_hom_fst_assoc]
    exact congrArg InducedCategory.Hom.hom (prod.map_fst f (𝟙 B))
  · simp only [Category.assoc, quasicategoryProductIso_hom_snd,
      CartesianMonoidalCategory.whiskerRight_snd]
    exact congrArg InducedCategory.Hom.hom
      ((prod.map_snd f (𝟙 B)).trans (Category.comp_id _))

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary map of the fixed-exponent enriched functor is postcomposition
on the chosen cotensors. -/
theorem quasicategory_fixedExponent_map (B : QCat.{u}) {D D' : QCat.{u}} (f : D ⟶ D') :
    (underlyingFunctor (fixedExponent (quasicategory B))).map f =
      (SimplicialCotensor.quasicategory B.obj D).postcompose
        (SimplicialCotensor.quasicategory B.obj D') f := by
  rw [fixedExponent_map, action]
  symm
  apply ((quasicategory B D').eq_homEquiv_symm_iff _ _).mpr
  rw [prod.map_id_id, Category.id_comp]
  rw [SimplicialCotensor.quasicategory_postcompose]
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, quasicategory_eval_hom, quasicategory_eval_hom,
    ← Category.assoc, quasicategoryProductIso_natural, Category.assoc]
  simp only [ObjectProperty.homMk_hom, Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc, ihom.ev_naturality]
  rfl

/-- Under inclusion in simplicial sets, exponentiation acts by the ambient
internal-hom map. -/
theorem quasicategory_fixedExponent_map_hom (B : QCat.{u}) {D D' : QCat.{u}} (f : D ⟶ D') :
    ((underlyingFunctor (fixedExponent (quasicategory B))).map f).hom = (ihom B.obj).map f.hom := by
  rw [quasicategory_fixedExponent_map, SimplicialCotensor.quasicategory_postcompose]
  rfl

/-- Exponentiation by any quasicategory preserves the native coherent isofibrations. -/
theorem quasicategory_fixedExponent_map_isIsofibration (B : QCat.{u}) {D D' : QCat.{u}}
    {f : D ⟶ D'} (hf : quasicategoryInfinityCosmos.isofibrations f) :
    quasicategoryInfinityCosmos.isofibrations
      ((underlyingFunctor (fixedExponent (quasicategory B))).map f) := by
  rw [quasicategoryInfinityCosmos_isofibrations_iff, quasicategory_fixedExponent_map]
  exact quasicategorySimplicialCotensor_map_isIsofibration B.obj hf

end

end LeanFormalizations.InfinityCosmos.SimplicialExponential
