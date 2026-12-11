module

public import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationVerticalNaturality
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMappingSpaces
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Coherent realization and vertically discrete products

Coherent realization carries the product of a simplicial space with a
vertically discrete simplicial set to the product of the realization with that
simplicial set. The formula on bisimplicial representables is natural in both
simplex indices. Both sides preserve colimits, so Yoneda density extends the
comparison to all simplicial spaces, including naturality in maps of the
horizontal weight.

Taking right adjoints gives the coherent nerve comparisons for simplicial
cotensors and mapping spaces. These are the ambient calculations in Riehl–Verity, *Elements of
∞-Category Theory*, Proposition E.2.2(ii) and the cotensor criterion of A.4.6.
-/

public section

open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private abbrev productRepresentable : SimplexCategory × SimplexCategory ⥤ SimplicialObject SSet.{u} :=
  (SSet.stdSimplex.{u}.prod (𝟭 _)) ⋙ uncurry.obj externalStandardSimplexFunctors.flip

private def productRepresentablePresheafIso :
    productRepresentable.{u} ⋙ bisimplicialPresheafEquivalence.functor ≅
      uliftYoneda.{u} := by
  refine NatIso.ofComponents (fun (p : SimplexCategory × SimplexCategory) ↦ ?_) ?_
  · refine NatIso.ofComponents (fun d ↦ ?_) (fun f ↦ ?_)
    · exact ((Equiv.ulift.prodCongr Equiv.ulift).trans Equiv.ulift.symm).toIso
    · ext a
      rfl
  · intro p p' f
    ext d a
    rfl

private def productRepresentableIso :
    productRepresentable.{u} ≅ uliftYoneda.{u} ⋙ bisimplicialPresheafEquivalence.inverse :=
  (Functor.rightUnitor _).symm ≪≫ isoWhiskerLeft _ bisimplicialPresheafEquivalence.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight productRepresentablePresheafIso bisimplicialPresheafEquivalence.inverse

private abbrev tensorProductRepresentable (K : SSet.{u}) :
    SimplexCategory × SimplexCategory ⥤ SimplicialObject SSet.{u} :=
  ((SSet.stdSimplex.{u} ⋙ tensorLeft K).prod (𝟭 _)) ⋙
    uncurry.obj externalStandardSimplexFunctors.flip

private def tensorProductRepresentableIso (K : SSet.{u}) :
    productRepresentable.{u} ⋙ tensorLeft (verticallyDiscrete.obj K) ≅
      tensorProductRepresentable K := by
  refine NatIso.ofComponents (fun (p : SimplexCategory × SimplexCategory) ↦ ?_) ?_
  · refine NatIso.ofComponents (fun m ↦ ?_) (fun f ↦ ?_)
    · refine NatIso.ofComponents (fun n ↦ ?_) (fun f ↦ ?_)
      · exact (Equiv.prodAssoc _ _ _).symm.toIso
      · ext a
        rfl
    · ext n a
      rfl
  · intro p p' f
    ext m n a
    rfl

private abbrev productWeights {D : Type*} [Category* D] (F : D ⥤ SSet.{u}) :
    D × SimplexCategory ⥤ SSet.{u} :=
  (F.prod (𝟭 _)) ⋙ uncurry.obj (ordinalGroupoidNerve ⋙ tensoringRight SSet.{u}).flip

private noncomputable def realizeExternalRepresentables {D : Type*} [Category* D] (F : D ⥤ SSet.{u}) :
    ((F.prod (𝟭 _)) ⋙ uncurry.obj externalStandardSimplexFunctors.flip) ⋙
      coherentNerveRealization ≅ productWeights F :=
  let external := uncurry.obj externalStandardSimplexFunctors.{u}.flip
  let realization := coherentNerveRealization.{u}
  let postcompose := (whiskeringRight _ _ _).obj realization
  Functor.associator _ external realization ≪≫
    isoWhiskerLeft _ (eqToIso (by
      rw [← uncurry_obj_curry_obj (F := external ⋙ realization)]
      congr 1
      apply (flippingEquiv.injective)
      change (Functor.curry.obj (external ⋙ realization)).flip = externalStandardSimplexFunctors ⋙ postcompose
      rw [curry_obj_comp_flip]
      dsimp only [external]
      rw [curry_obj_uncurry_obj]
      rfl)) ≪≫
    isoWhiskerLeft _ (uncurry.mapIso ((flipFunctor _ _ _).mapIso
      coherentNerveRealizationExternalStandardSimplexFunctorsIso))

private def productWeightsAssocIso (K : SSet.{u}) :
    productWeights (SSet.stdSimplex ⋙ tensorLeft K) ≅
      productWeights SSet.stdSimplex ⋙ tensorLeft K := by
  refine NatIso.ofComponents (fun (p : SimplexCategory × SimplexCategory) ↦
    α_ K (SSet.stdSimplex.obj p.1) (ordinalGroupoidNerve.obj p.2)) ?_
  intro p p' f
  change ((K ◁ SSet.stdSimplex.map f.1) ▷ ordinalGroupoidNerve.obj p.2) ≫
        (𝟙 _ ⊗ₘ ordinalGroupoidNerve.map f.2) ≫
        (α_ K (SSet.stdSimplex.obj p'.1) (ordinalGroupoidNerve.obj p'.2)).hom =
      (α_ K (SSet.stdSimplex.obj p.1) (ordinalGroupoidNerve.obj p.2)).hom ≫
        (K ◁ ((SSet.stdSimplex.map f.1 ▷ ordinalGroupoidNerve.obj p.2) ≫
          (𝟙 _ ⊗ₘ ordinalGroupoidNerve.map f.2)))
  simpa only [tensorHom_def, id_tensorHom, id_whiskerRight, Category.id_comp, Category.comp_id,
    Category.assoc] using
    (associator_naturality (𝟙 K) (SSet.stdSimplex.map f.1) (ordinalGroupoidNerve.map f.2))

private noncomputable def compareOnProductRepresentables (K : SSet.{u}) :
    (productRepresentable ⋙ tensorLeft (verticallyDiscrete.obj K)) ⋙ coherentNerveRealization ≅
      (productRepresentable ⋙ coherentNerveRealization) ⋙ tensorLeft K :=
  isoWhiskerRight (tensorProductRepresentableIso K) _ ≪≫
    realizeExternalRepresentables (SSet.stdSimplex ⋙ tensorLeft K) ≪≫
    productWeightsAssocIso K ≪≫
    isoWhiskerRight (realizeExternalRepresentables SSet.stdSimplex).symm _

private noncomputable abbrev projectionSource (K : SSet.{u}) :
    SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  tensorLeft (verticallyDiscrete.obj K) ⋙ coherentNerveRealization

private noncomputable abbrev projectionTarget (K : SSet.{u}) :
    SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  coherentNerveRealization ⋙ tensorLeft K

private noncomputable def projectionSourceMap {K L : SSet.{u}} (k : K ⟶ L) :
    projectionSource K ⟶ projectionSource L :=
  whiskerRight ((curriedTensor _).map (verticallyDiscrete.map k)) coherentNerveRealization

private noncomputable def projectionTargetMap {K L : SSet.{u}} (k : K ⟶ L) :
    projectionTarget K ⟶ projectionTarget L :=
  whiskerLeft coherentNerveRealization ((curriedTensor _).map k)

set_option backward.isDefEq.respectTransparency false in
private theorem realizeExternalRepresentables_app {D : Type*} [Category* D] (F : D ⥤ SSet.{u})
    (p : D × SimplexCategory) :
    (realizeExternalRepresentables F).app p =
      (coherentNerveRealizationExternalStandardSimplexFunctorsIso.app p.2).app (F.obj p.1) := by
  apply Iso.ext
  simp [realizeExternalRepresentables]

set_option backward.isDefEq.respectTransparency false in
private theorem compareOnProductRepresentables_natural_weight {K L : SSet.{u}} (k : K ⟶ L)
    (p : SimplexCategory × SimplexCategory) :
    (projectionSourceMap k).app (productRepresentable.obj p) ≫
        (compareOnProductRepresentables L).hom.app p =
      (compareOnProductRepresentables K).hom.app p ≫
        (projectionTargetMap k).app (productRepresentable.obj p) := by
  let D := SSet.stdSimplex.{u}.obj p.1
  let I := ordinalGroupoidNerve.{u}.obj p.2
  let E := externalStandardSimplexFunctors.{u}.obj p.2
  let R := coherentNerveRealization.{u}
  let e := coherentNerveRealizationExternalStandardSimplexFunctorsIso.{u}.app p.2
  have h₁ :
      (verticallyDiscrete.map k ▷ productRepresentable.obj p) ≫
        (tensorProductRepresentableIso L).hom.app p =
      (tensorProductRepresentableIso K).hom.app p ≫ E.map (k ▷ D) := by
    ext m n x
    rfl
  have h₂ : R.map (E.map (k ▷ D)) ≫ e.hom.app (L ⊗ D) =
      e.hom.app (K ⊗ D) ≫ (k ▷ D) ▷ I :=
    e.hom.naturality (k ▷ D)
  simp only [compareOnProductRepresentables, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, whiskerRight_app, productWeightsAssocIso,
    Iso.symm_hom, ← Iso.app_hom, ← Iso.app_inv, realizeExternalRepresentables_app]
  change R.map (verticallyDiscrete.map k ▷ productRepresentable.obj p) ≫
        R.map ((tensorProductRepresentableIso L).hom.app p) ≫
        e.hom.app (L ⊗ D) ≫ (α_ L D I).hom ≫ L ◁ e.inv.app D =
      (R.map ((tensorProductRepresentableIso K).hom.app p) ≫
        e.hom.app (K ⊗ D) ≫ (α_ K D I).hom ≫ K ◁ e.inv.app D) ≫
        k ▷ R.obj (productRepresentable.obj p)
  simp only [Category.assoc]
  rw [← R.map_comp_assoc, h₁, R.map_comp_assoc, reassoc_of% h₂,
    associator_naturality_left_assoc, ← whisker_exchange]
  rfl

private noncomputable def compareOnRepresentables (K : SSet.{u}) :
    uliftYoneda.{u} ⋙ (bisimplicialPresheafEquivalence.inverse ⋙ projectionSource K) ≅
      uliftYoneda.{u} ⋙ (bisimplicialPresheafEquivalence.inverse ⋙ projectionTarget K) :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight productRepresentableIso.symm _ ≪≫
    (Functor.associator _ _ _).symm ≪≫ compareOnProductRepresentables K ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerRight productRepresentableIso _ ≪≫
    Functor.associator _ _ _

private noncomputable def projectionAllPresheaves (K : SSet.{u}) :
    bisimplicialPresheafEquivalence.inverse ⋙ projectionSource K ≅
      bisimplicialPresheafEquivalence.inverse ⋙ projectionTarget K := by
  letI := coherentNerveAdjunction.{u}.leftAdjoint_preservesColimits
  exact (Presheaf.uniqueExtensionAlongULiftYoneda.{u} _
    (compareOnRepresentables K).symm) ≪≫
    (Presheaf.uniqueExtensionAlongULiftYoneda.{u} _ (Iso.refl _)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem projectionAllPresheaves_hom_app_uliftYoneda (K : SSet.{u})
    (p : SimplexCategory × SimplexCategory) :
    (projectionAllPresheaves K).hom.app (uliftYoneda.obj p) =
      (compareOnRepresentables K).hom.app p := by
  let := coherentNerveAdjunction.{u}.leftAdjoint_preservesColimits
  let S := bisimplicialPresheafEquivalence.inverse ⋙ projectionSource K
  let T := bisimplicialPresheafEquivalence.inverse ⋙ projectionTarget K
  let e := compareOnRepresentables K
  let α := uliftYoneda.leftKanExtensionUnit (uliftYoneda ⋙ T)
  let : S.IsLeftKanExtension e.inv :=
    Presheaf.isLeftKanExtension_of_preservesColimits S e.symm
  let : T.IsLeftKanExtension (𝟙 (uliftYoneda ⋙ T)) :=
    Presheaf.isLeftKanExtension_of_preservesColimits T (Iso.refl (uliftYoneda ⋙ T))
  have hS := S.descOfIsLeftKanExtension_fac_app e.inv _ α p
  have hT := (uliftYoneda.leftKanExtension (uliftYoneda ⋙ T)).descOfIsLeftKanExtension_fac_app
    α T (𝟙 _) p
  rw [← cancel_epi (e.inv.app p)]
  change e.inv.app p ≫
      ((Presheaf.uniqueExtensionAlongULiftYoneda S e.symm).hom.app (uliftYoneda.obj p) ≫
        (Presheaf.uniqueExtensionAlongULiftYoneda T (Iso.refl _)).inv.app (uliftYoneda.obj p)) =
    e.inv.app p ≫ e.hom.app p
  rw [← Category.assoc]
  change (e.inv.app p ≫ (S.descOfIsLeftKanExtension e.inv _ α).app (uliftYoneda.obj p)) ≫
      ((uliftYoneda.leftKanExtension (uliftYoneda ⋙ T)).descOfIsLeftKanExtension
        α T (𝟙 _)).app (uliftYoneda.obj p) = e.inv.app p ≫ e.hom.app p
  rw [hS, hT, e.inv_hom_id_app]
  rfl

private theorem transportNaturality
    {C D : Type*} [Category* C] [Category* D] {F F' G G' : C ⥤ D}
    {α : F ⟶ F'} {β : G ⟶ G'} {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
    {s : F.obj Y ⟶ G.obj Y} {t : F'.obj Y ⟶ G'.obj Y}
    (h : α.app Y ≫ t = s ≫ β.app Y) :
    α.app X ≫ F'.map f ≫ t ≫ G'.map g = F.map f ≫ s ≫ G.map g ≫ β.app X := by
  rw [← α.naturality_assoc, reassoc_of% h, ← β.naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem projectionAllPresheaves_natural_weight {K L : SSet.{u}} (k : K ⟶ L) :
    whiskerLeft bisimplicialPresheafEquivalence.inverse (projectionSourceMap k) ≫
        (projectionAllPresheaves L).hom =
      (projectionAllPresheaves K).hom ≫
        whiskerLeft bisimplicialPresheafEquivalence.inverse (projectionTargetMap k) := by
  let := coherentNerveAdjunction.{u}.leftAdjoint_preservesColimits
  let S := bisimplicialPresheafEquivalence.inverse ⋙ projectionSource K
  let y := uliftYoneda.{u} (C := SimplexCategory × SimplexCategory)
  apply S.hom_ext_of_isLeftKanExtension (𝟙 (y ⋙ S))
  apply NatTrans.ext
  funext p
  simp only [NatTrans.comp_app, Category.id_comp, whiskerLeft_app]
  change (projectionSourceMap k).app _ ≫ (projectionAllPresheaves L).hom.app (uliftYoneda.obj p) =
    (projectionAllPresheaves K).hom.app (uliftYoneda.obj p) ≫ (projectionTargetMap k).app _
  rw [projectionAllPresheaves_hom_app_uliftYoneda, projectionAllPresheaves_hom_app_uliftYoneda]
  let e := productRepresentableIso.app p
  simp only [compareOnRepresentables, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id, isoWhiskerRight_hom, whiskerRight_app, Iso.symm_hom,
    Category.assoc]
  change (projectionSourceMap k).app _ ≫
      (projectionSource L).map e.inv ≫ (compareOnProductRepresentables L).hom.app p ≫
        (projectionTarget L).map e.hom =
    (projectionSource K).map e.inv ≫ (compareOnProductRepresentables K).hom.app p ≫
      (projectionTarget K).map e.hom ≫ (projectionTargetMap k).app _
  exact transportNaturality e.inv e.hom (compareOnProductRepresentables_natural_weight k p)

/-- Coherent realization carries the product with a vertically discrete simplicial
set to the product with that simplicial set, naturally in the simplicial space. -/
noncomputable def coherentNerveRealizationProjectionIso (K : SSet.{u}) :
    tensorLeft (verticallyDiscrete.obj K) ⋙ coherentNerveRealization ≅
      coherentNerveRealization ⋙ tensorLeft K :=
  let E := bisimplicialPresheafEquivalence.{u}
  (Functor.leftUnitor _).symm ≪≫ isoWhiskerRight E.unitIso (projectionSource K) ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft E.functor (projectionAllPresheaves K) ≪≫
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight E.unitIso.symm (projectionTarget K) ≪≫
    Functor.leftUnitor _

set_option backward.isDefEq.respectTransparency false in
/-- The projection formula for coherent realization commutes with maps of the
horizontal weight. -/
theorem coherentNerveRealizationProjectionIso_natural_weight {K L : SSet.{u}} (k : K ⟶ L)
    (X : SimplicialObject SSet.{u}) :
    coherentNerveRealization.map (verticallyDiscrete.map k ▷ X) ≫
        (coherentNerveRealizationProjectionIso L).hom.app X =
      (coherentNerveRealizationProjectionIso K).hom.app X ≫
        k ▷ coherentNerveRealization.obj X := by
  let E := bisimplicialPresheafEquivalence.{u}
  let e := E.unitIso.app X
  have h := NatTrans.congr_app (projectionAllPresheaves_natural_weight k) (E.functor.obj X)
  simp only [coherentNerveRealizationProjectionIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Iso.symm_hom,
    Functor.associator_hom_app, Functor.leftUnitor_hom_app, Category.id_comp,
    Category.assoc]
  change (projectionSourceMap k).app X ≫
      (projectionSource L).map e.hom ≫
        (projectionAllPresheaves L).hom.app (E.functor.obj X) ≫ (projectionTarget L).map e.inv =
    (projectionSource K).map e.hom ≫ (projectionAllPresheaves K).hom.app (E.functor.obj X) ≫
        (projectionTarget K).map e.inv ≫ (projectionTargetMap k).app X
  exact transportNaturality e.hom e.inv h

/-- The coherent nerve commutes with ambient simplicial cotensors, viewed as
exponentials by the vertically discrete weight on the simplicial-space side. -/
noncomputable def coherentNerveCotensorIso (K : SSet.{u}) :
    coherentNerve ⋙ ihom (verticallyDiscrete.obj K) ≅ ihom K ⋙ coherentNerve :=
  (((ihom.adjunction (verticallyDiscrete.obj K)).comp coherentNerveAdjunction).ofNatIsoLeft
    (coherentNerveRealizationProjectionIso K)).rightAdjointUniq
      (coherentNerveAdjunction.comp (ihom.adjunction K))

set_option backward.isDefEq.respectTransparency false in
private noncomputable def realizationTensorLeftIso (X : SimplicialObject SSet.{u}) :
    (verticallyDiscrete ⋙ tensorLeft X) ⋙ coherentNerveRealization ≅
      tensorLeft (coherentNerveRealization.obj X) :=
  NatIso.ofComponents (fun K ↦
    coherentNerveRealization.mapIso (β_ X (verticallyDiscrete.obj K)) ≪≫
      (coherentNerveRealizationProjectionIso K).app X ≪≫
      (β_ K (coherentNerveRealization.obj X))) (fun {K L} k ↦ by
    let R := coherentNerveRealization.{u}
    have h : R.map (X ◁ verticallyDiscrete.map k) ≫ R.map (β_ X (verticallyDiscrete.obj L)).hom =
        R.map (β_ X (verticallyDiscrete.obj K)).hom ≫ R.map (verticallyDiscrete.map k ▷ X) := by
      rw [← R.map_comp, ← R.map_comp, BraidedCategory.braiding_naturality_right]
    have hProjection := coherentNerveRealizationProjectionIso_natural_weight k X
    change R.map (X ◁ verticallyDiscrete.map k) ≫
        (R.map (β_ X (verticallyDiscrete.obj L)).hom ≫
          (coherentNerveRealizationProjectionIso L).hom.app X ≫ (β_ L (R.obj X)).hom) =
      (R.map (β_ X (verticallyDiscrete.obj K)).hom ≫
        (coherentNerveRealizationProjectionIso K).hom.app X ≫ (β_ K (R.obj X)).hom) ≫
        R.obj X ◁ k
    simp only [Category.assoc]
    rw [reassoc_of% h, reassoc_of% hProjection,
      BraidedCategory.braiding_naturality_left])

/-- For an arbitrary simplicial space, the zero row of its internal hom into the
coherent nerve of a simplicial set is the internal hom out of its realization.
The comparison is natural in the simplicial-set target. -/
noncomputable def coherentNerveMappingSpaceIso (X : SimplicialObject SSet.{u}) :
    coherentNerve ⋙ ihom X ⋙ rowZero ≅ ihom (coherentNerveRealization.obj X) :=
  let adj := (verticallyDiscreteAdjRowZero.comp (ihom.adjunction X)).comp coherentNerveAdjunction
  (adj.ofNatIsoLeft (realizationTensorLeftIso X)).rightAdjointUniq
    (ihom.adjunction (coherentNerveRealization.obj X))

private noncomputable abbrev mappingSourceAdj (X : SimplicialObject SSet.{u}) :=
  (verticallyDiscreteAdjRowZero.comp (ihom.adjunction X)).comp coherentNerveAdjunction

private noncomputable abbrev mappingTargetAdj (X : SimplicialObject SSet.{u}) :=
  ihom.adjunction (coherentNerveRealization.obj X)

private noncomputable abbrev realizationTensorLeftMap {X Y : SimplicialObject SSet.{u}}
    (f : X ⟶ Y) :=
  whiskerRight (whiskerLeft verticallyDiscrete ((tensoringLeft _).map f)) coherentNerveRealization

set_option backward.isDefEq.respectTransparency false in
private theorem realizationTensorLeftIso_natural_source {X Y : SimplicialObject SSet.{u}}
    (f : X ⟶ Y) :
    realizationTensorLeftMap f ≫ (realizationTensorLeftIso Y).hom =
      (realizationTensorLeftIso X).hom ≫ (tensoringLeft SSet).map (coherentNerveRealization.map f) := by
  apply NatTrans.ext
  funext K
  let R := coherentNerveRealization.{u}
  let dK := verticallyDiscrete.obj K
  have hBraiding : R.map (f ▷ dK) ≫ R.map (β_ Y dK).hom =
      R.map (β_ X dK).hom ≫ R.map (dK ◁ f) := by
    rw [← R.map_comp, ← R.map_comp, BraidedCategory.braiding_naturality_left]
  have hProjection : R.map (dK ◁ f) ≫ (coherentNerveRealizationProjectionIso K).hom.app Y =
      (coherentNerveRealizationProjectionIso K).hom.app X ≫ K ◁ R.map f :=
    (coherentNerveRealizationProjectionIso K).hom.naturality f
  change R.map (f ▷ dK) ≫
      (R.map (β_ Y dK).hom ≫ (coherentNerveRealizationProjectionIso K).hom.app Y ≫ (β_ K (R.obj Y)).hom) =
    (R.map (β_ X dK).hom ≫ (coherentNerveRealizationProjectionIso K).hom.app X ≫ (β_ K (R.obj X)).hom) ≫
      R.map f ▷ K
  simp only [Category.assoc]
  rw [reassoc_of% hBraiding, reassoc_of% hProjection, BraidedCategory.braiding_naturality_right]

private theorem realizationTensorLeftMap_mate {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) :
    conjugateEquiv (mappingSourceAdj Y) (mappingSourceAdj X) (realizationTensorLeftMap f) =
      whiskerRight (whiskerLeft coherentNerve (pre f)) rowZero := by
  rw [conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft]
  rfl

private theorem coherentNerveMappingSpaceIso_hom_eq_mate (X : SimplicialObject SSet.{u}) :
    (coherentNerveMappingSpaceIso X).hom =
      conjugateEquiv (mappingSourceAdj X) (mappingTargetAdj X) (realizationTensorLeftIso X).inv := by
  apply NatTrans.ext
  funext B
  let a := mappingSourceAdj X
  let b := mappingTargetAdj X
  let e := realizationTensorLeftIso X
  apply (b.homEquiv _ _).symm.injective
  change (b.homEquiv _ _).symm ((Adjunction.rightAdjointUniq (a.ofNatIsoLeft e) b).hom.app B) =
    (b.homEquiv _ _).symm ((conjugateEquiv a b e.inv).app B)
  rw [Adjunction.homEquiv_symm_rightAdjointUniq_hom_app, Adjunction.homEquiv_symm_apply,
    conjugateEquiv_counit]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The coherent nerve mapping-space comparison commutes with precomposition
by a map of simplicial spaces and by its realization. -/
theorem coherentNerveMappingSpaceIso_natural_source {X Y : SimplicialObject SSet.{u}}
    (f : X ⟶ Y) :
    whiskerRight (whiskerLeft coherentNerve (pre f)) rowZero ≫ (coherentNerveMappingSpaceIso X).hom =
      (coherentNerveMappingSpaceIso Y).hom ≫ pre (coherentNerveRealization.map f) := by
  have h := realizationTensorLeftIso_natural_source f
  have hInv : (realizationTensorLeftIso X).inv ≫ realizationTensorLeftMap f =
      (tensoringLeft SSet).map (coherentNerveRealization.map f) ≫ (realizationTensorLeftIso Y).inv := by
    rw [← cancel_epi (realizationTensorLeftIso X).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  rw [coherentNerveMappingSpaceIso_hom_eq_mate, coherentNerveMappingSpaceIso_hom_eq_mate,
    ← realizationTensorLeftMap_mate]
  change _ = _ ≫ conjugateEquiv (mappingTargetAdj Y) (mappingTargetAdj X)
    ((tensoringLeft SSet).map (coherentNerveRealization.map f))
  calc
    _ = conjugateEquiv (mappingSourceAdj Y) (mappingTargetAdj X)
        ((realizationTensorLeftIso X).inv ≫ realizationTensorLeftMap f) :=
      conjugateEquiv_comp (mappingSourceAdj Y) (mappingSourceAdj X) (mappingTargetAdj X) _ _
    _ = conjugateEquiv (mappingSourceAdj Y) (mappingTargetAdj X)
        ((tensoringLeft SSet).map (coherentNerveRealization.map f) ≫ (realizationTensorLeftIso Y).inv) :=
      congrArg _ hInv
    _ = _ :=
      (conjugateEquiv_comp (mappingSourceAdj Y) (mappingTargetAdj Y) (mappingTargetAdj X) _ _).symm

-- The horizontal boundary of the walking arrow contributes two separate points.
noncomputable example :
    let X := verticallyDiscrete.obj ((SSet.boundary.{0} 1 : (Δ[1] : SSet.{0}).Subcomplex) : SSet.{0})
    coherentNerveRealization.obj (verticallyDiscrete.obj (Δ[1] : SSet.{0}) ⊗ X) ≅
      (Δ[1] : SSet.{0}) ⊗ coherentNerveRealization.obj X :=
  (coherentNerveRealizationProjectionIso Δ[1]).app _

-- Test a face of the horizontal weight with a vertical boundary as part of the source.
example :
    let X := verticallyDiscrete.obj (Δ[1] : SSet.{u}) ⊗
      (Functor.const SimplexCategoryᵒᵖ).obj (∂Δ[1] : SSet.{u})
    let k := SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2))
    coherentNerveRealization.map (verticallyDiscrete.map k ▷ X) ≫
        (coherentNerveRealizationProjectionIso Δ[1]).hom.app X =
      (coherentNerveRealizationProjectionIso Δ[0]).hom.app X ≫
        k ▷ coherentNerveRealization.obj X :=
  coherentNerveRealizationProjectionIso_natural_weight _ _

-- Test naturality in the target with a vertical boundary in the source.
example :
    let X := verticallyDiscrete.obj (Δ[1] : SSet.{u}) ⊗
      (Functor.const SimplexCategoryᵒᵖ).obj (∂Δ[1] : SSet.{u})
    let p := SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2))
    (coherentNerve ⋙ ihom X ⋙ rowZero).map p ≫
        (coherentNerveMappingSpaceIso X).hom.app Δ[1] =
      (coherentNerveMappingSpaceIso X).hom.app Δ[0] ≫
        (ihom (coherentNerveRealization.obj X)).map p :=
  (coherentNerveMappingSpaceIso _).hom.naturality _

-- Test precomposition with a horizontal face while keeping the vertical boundary.
example :
    let V := (Functor.const SimplexCategoryᵒᵖ).obj (∂Δ[1] : SSet.{u})
    let X := verticallyDiscrete.obj (Δ[0] : SSet.{u}) ⊗ V
    let Y := verticallyDiscrete.obj (Δ[1] : SSet.{u}) ⊗ V
    let f : X ⟶ Y := verticallyDiscrete.map (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) ▷ V
    rowZero.map ((pre f).app (coherentNerve.obj Δ[1])) ≫ (coherentNerveMappingSpaceIso X).hom.app Δ[1] =
      (coherentNerveMappingSpaceIso Y).hom.app Δ[1] ≫ (pre (coherentNerveRealization.map f)).app Δ[1] :=
  NatTrans.congr_app (coherentNerveMappingSpaceIso_natural_source _) Δ[1]

end LeanFormalizations.CompleteSegalSpaces
