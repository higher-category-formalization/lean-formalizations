module

public import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationVerticalNaturality
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMappingSpaces
public import LeanFormalizations.CompleteSegalSpaces.VerticallyDiscreteRealization
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor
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
open CartesianMonoidalCategory (fst snd lift)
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

set_option backward.isDefEq.respectTransparency false in
private theorem projectionIso_hom_app_inverse (K : SSet.{u})
    (P : (SimplexCategory × SimplexCategory)ᵒᵖ ⥤ Type u) :
    (coherentNerveRealizationProjectionIso K).hom.app (bisimplicialPresheafEquivalence.inverse.obj P) =
      (projectionAllPresheaves K).hom.app P := by
  let E := bisimplicialPresheafEquivalence.{u}
  let e := E.counitIso.app P
  have h : (projectionSource K).map (E.inverse.map (E.counitInv.app P)) ≫
      (projectionAllPresheaves K).hom.app (E.functor.obj (E.inverse.obj P)) =
    (projectionAllPresheaves K).hom.app P ≫ (projectionTarget K).map (E.inverse.map (E.counitInv.app P)) :=
    (projectionAllPresheaves K).hom.naturality e.inv
  simp only [coherentNerveRealizationProjectionIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Iso.symm_hom,
    Functor.associator_hom_app, Functor.leftUnitor_hom_app, Category.id_comp]
  change (projectionSource K).map (E.unit.app (E.inverse.obj P)) ≫
      (projectionAllPresheaves K).hom.app (E.functor.obj (E.inverse.obj P)) ≫
      (projectionTarget K).map (E.unitInv.app (E.inverse.obj P)) =
    (projectionAllPresheaves K).hom.app P
  rw [E.unit_app_inverse, E.unitInv_app_inverse]
  calc
    _ = ((projectionAllPresheaves K).hom.app P ≫
          (projectionTarget K).map (E.inverse.map (E.counitInv.app P))) ≫
        (projectionTarget K).map (E.inverse.map (E.counit.app P)) :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)
    _ = _ := by
      rw [Category.assoc, ← (projectionTarget K).map_comp, ← E.inverse.map_comp]
      rw [E.counitIso.inv_hom_id_app]
      change (projectionAllPresheaves K).hom.app P ≫
        (projectionTarget K).map (E.inverse.map (𝟙 P)) = _
      rw [E.inverse.map_id, (projectionTarget K).map_id]
      exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem projectionIso_hom_app_productRepresentable (K : SSet.{u})
    (p : SimplexCategory × SimplexCategory) :
    (coherentNerveRealizationProjectionIso K).hom.app (productRepresentable.obj p) =
      (compareOnProductRepresentables K).hom.app p := by
  let e := productRepresentableIso.app p
  have he := (projectionIso_hom_app_inverse K (uliftYoneda.obj p)).trans
    (projectionAllPresheaves_hom_app_uliftYoneda K p)
  have h : (projectionSource K).map e.hom ≫ (compareOnRepresentables K).hom.app p =
      (coherentNerveRealizationProjectionIso K).hom.app (productRepresentable.obj p) ≫
        (projectionTarget K).map e.hom :=
    (congrArg ((projectionSource K).map e.hom ≫ ·) he).symm.trans
      ((coherentNerveRealizationProjectionIso K).hom.naturality e.hom)
  simp only [compareOnRepresentables, Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id, isoWhiskerRight_hom, whiskerRight_app, Iso.symm_hom] at h
  change (projectionSource K).map e.hom ≫
      (projectionSource K).map e.inv ≫ (compareOnProductRepresentables K).hom.app p ≫
        (projectionTarget K).map e.hom =
    (coherentNerveRealizationProjectionIso K).hom.app (productRepresentable.obj p) ≫
      (projectionTarget K).map e.hom at h
  have hId := ((projectionSource K).mapIso e).hom_inv_id
  change (projectionSource K).map e.hom ≫ (projectionSource K).map e.inv = 𝟙 _ at hId
  have hc := (Category.assoc ((projectionSource K).map e.hom) ((projectionSource K).map e.inv)
    ((compareOnProductRepresentables K).hom.app p ≫ (projectionTarget K).map e.hom)).symm.trans
      ((congrArg (· ≫ _) hId).trans (Category.id_comp _))
  exact (cancel_mono ((projectionTarget K).map e.hom)).1 (h.symm.trans hc)

set_option backward.isDefEq.respectTransparency false in
private theorem hom_ext_on_productRepresentables (K : SSet.{u})
    {G : SimplicialObject SSet.{u} ⥤ SSet.{u}} {a b : projectionSource K ⟶ G}
    (h : ∀ p, a.app (productRepresentable.obj p) = b.app (productRepresentable.obj p)) : a = b := by
  let := coherentNerveAdjunction.{u}.leftAdjoint_preservesColimits
  let E := bisimplicialPresheafEquivalence.{u}
  let F := projectionSource K
  let S := E.inverse ⋙ F
  let y := uliftYoneda.{u} (C := SimplexCategory × SimplexCategory)
  have hp : whiskerLeft E.inverse a = whiskerLeft E.inverse b := by
    apply S.hom_ext_of_isLeftKanExtension (𝟙 (y ⋙ S))
    apply NatTrans.ext
    funext p
    let e := productRepresentableIso.app p
    simp only [Category.id_comp, whiskerLeft_app]
    change a.app (E.inverse.obj (y.obj p)) = b.app (E.inverse.obj (y.obj p))
    apply (cancel_epi (F.map e.hom)).1
    exact (a.naturality e.hom).trans ((congrArg (· ≫ G.map e.hom) (h p)).trans
      (b.naturality e.hom).symm)
  apply NatTrans.ext
  funext X
  let e := E.unitIso.app X
  apply (cancel_mono (G.map e.hom)).1
  exact (a.naturality e.hom).symm.trans
    ((congrArg (F.map e.hom ≫ ·) (NatTrans.congr_app hp (E.functor.obj X))).trans (b.naturality e.hom))

set_option backward.isDefEq.respectTransparency false in
private theorem compareOnProductRepresentables_snd (K : SSet.{u})
    (p : SimplexCategory × SimplexCategory) :
    (compareOnProductRepresentables K).hom.app p ≫
        snd K (coherentNerveRealization.obj (productRepresentable.obj p)) =
      coherentNerveRealization.map (snd (verticallyDiscrete.obj K) (productRepresentable.obj p)) := by
  let D := SSet.stdSimplex.{u}.obj p.1
  let I := ordinalGroupoidNerve.{u}.obj p.2
  let E := externalStandardSimplexFunctors.{u}.obj p.2
  let R := coherentNerveRealization.{u}
  let e := coherentNerveRealizationExternalStandardSimplexFunctorsIso.{u}.app p.2
  have hσ : (tensorProductRepresentableIso K).hom.app p ≫ E.map (snd K D) =
      snd (verticallyDiscrete.obj K) (productRepresentable.obj p) := by
    ext m n x
    rfl
  have hα : (α_ K D I).hom ≫ snd K (D ⊗ I) = snd K D ▷ I := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have he : R.map (E.map (snd K D)) ≫ e.hom.app D =
      e.hom.app (K ⊗ D) ≫ snd K D ▷ I :=
    e.hom.naturality (snd K D)
  simp only [compareOnProductRepresentables, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, whiskerRight_app, productWeightsAssocIso, Iso.symm_hom,
    ← Iso.app_hom, ← Iso.app_inv, realizeExternalRepresentables_app]
  change (R.map ((tensorProductRepresentableIso K).hom.app p) ≫
      e.hom.app (K ⊗ D) ≫ (α_ K D I).hom ≫ K ◁ e.inv.app D) ≫ snd K (R.obj (E.obj D)) =
    R.map (snd (verticallyDiscrete.obj K) (productRepresentable.obj p))
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, reassoc_of% hα,
    ← reassoc_of% he, e.hom_inv_id_app]
  change R.map ((tensorProductRepresentableIso K).hom.app p) ≫ R.map (E.map (snd K D)) ≫
    𝟙 (R.obj (E.obj D)) = R.map (snd (verticallyDiscrete.obj K) (productRepresentable.obj p))
  rw [Category.comp_id, ← R.map_comp, hσ]

set_option backward.isDefEq.respectTransparency false in
private theorem rowZero_recovery_comp_curry_snd (A : SSet.{u}) :
    coherentNerveCompRowZeroIso.hom.app A ≫ curry (snd (ordinalGroupoidNerve.obj ⦋0⦌) A) =
      (coherentNerveHorizontalColumnIso 0).hom.app A := by
  ext m x
  let I := ordinalGroupoidNerve.{u}.obj ⦋0⦌
  let D := SSet.stdSimplex.{u}.obj m.unop
  have hβ : snd I D ≫ lift (𝟙 D) (ordinalGroupoidNerveZeroIsTerminal.from D) = (β_ D I).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id] using
        (CartesianMonoidalCategory.braiding_inv_fst D I).symm
    · exact ordinalGroupoidNerveZeroIsTerminal.hom_ext _ _
  change (curry (snd I A)).app m ((coherentNerveCompRowZeroIso.hom.app A).app m x) =
    ((coherentNerveHorizontalColumnIso 0).hom.app A).app m x
  rw [coherentNerveCompRowZeroIso_hom_app_apply, coherentNerveHorizontalColumnIso_hom_app_apply,
    ← SSet.yonedaEquiv_comp, ← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd,
    ← Category.assoc, hβ]

private theorem homEquiv_leftAdjointUniq_comp
    {C D : Type*} [Category* C] [Category* D] {F F' : C ⥤ D} {G : D ⥤ C}
    (a : F ⊣ G) (b : F' ⊣ G) {X : C} {Y : D} (f : F'.obj X ⟶ Y) :
    a.homEquiv X Y ((a.leftAdjointUniq b).hom.app X ≫ f) = b.homEquiv X Y f := by
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    Adjunction.homEquiv_unit]

set_option backward.isDefEq.respectTransparency false in
private theorem externalRealization_zero_fst (B : SSet.{u}) :
    (coherentNerveRealizationExternalStandardSimplexIso 0).hom.app B ≫
        fst B (ordinalGroupoidNerve.obj ⦋0⦌) =
      coherentNerveRealization.map (externalStandardSimplexZeroIso.hom.app B) ≫
        verticallyDiscreteRealizationIso.hom.app B := by
  let I := ordinalGroupoidNerve.{u}.obj ⦋0⦌
  let s := verticalSimplexAdjunction.{u} 0
  let a := s.comp coherentNerveAdjunction
  let b := ihom.adjunction I
  let e := coherentNerveHorizontalColumnIso.{u} 0
  apply ((a.ofNatIsoRight e).homEquiv B B).injective
  rw [coherentNerveRealizationExternalStandardSimplexIso_eq]
  change (a.ofNatIsoRight e).homEquiv B B
      (((a.ofNatIsoRight e).leftAdjointUniq b).hom.app B ≫ (β_ I B).hom ≫ fst B I) =
    (a.ofNatIsoRight e).homEquiv B B
      (coherentNerveRealization.map (externalStandardSimplexZeroIso.hom.app B) ≫
        verticallyDiscreteRealizationIso.hom.app B)
  rw [CartesianMonoidalCategory.braiding_hom_fst, homEquiv_leftAdjointUniq_comp,
    Adjunction.homEquiv_ofNatIsoRight_apply]
  have hm :
      a.homEquiv B B (coherentNerveRealization.map (externalStandardSimplexZeroIso.hom.app B) ≫
        verticallyDiscreteRealizationIso.hom.app B) = coherentNerveCompRowZeroIso.inv.app B := by
    change (s.comp coherentNerveAdjunction).homEquiv B B _ = _
    rw [Adjunction.comp_homEquiv]
    change s.homEquiv B (coherentNerve.obj B)
      (coherentNerveAdjunction.homEquiv _ _
        (coherentNerveRealization.map (externalStandardSimplexZeroIso.hom.app B) ≫
          verticallyDiscreteRealizationIso.hom.app B)) = _
    rw [coherentNerveAdjunction.homEquiv_naturality_left,
      externalStandardSimplexZeroIso_homEquiv]
    exact verticallyDiscreteRealizationIso_hom_mate_comp B
  rw [hm]
  change curry (snd I B) = coherentNerveCompRowZeroIso.inv.app B ≫ e.hom.app B
  rw [← rowZero_recovery_comp_curry_snd B, Iso.inv_hom_id_app_assoc]

private noncomputable def externalProjection (B : SSet.{u}) (n : SimplexCategory) :
    (externalStandardSimplexFunctors.obj n).obj B ⟶ verticallyDiscrete.obj B :=
  (externalStandardSimplexFunctors.map (SimplexCategory.isTerminalZero.from n)).app B ≫
    externalStandardSimplexZeroIso.hom.app B

set_option backward.isDefEq.respectTransparency false in
private theorem externalProjection_app (B : SSet.{u}) (n : SimplexCategory) (m d : SimplexCategoryᵒᵖ)
    (x : B.obj m) (t : (SSet.stdSimplex.{u}.obj n).obj d) :
    ((externalProjection B n).app m).app d (x, t) = x := by
  change (((externalStandardSimplexZeroIso.hom.app B).app m).app d)
    (x, (SSet.stdSimplex.map (SimplexCategory.isTerminalZero.from n)).app d t) = x
  exact externalStandardSimplexZeroIso_hom_app_apply B m d _ _

set_option backward.isDefEq.respectTransparency false in
private theorem externalRealization_fst (B : SSet.{u}) (n : SimplexCategory) :
    (coherentNerveRealizationExternalStandardSimplexFunctorsIso.app n).hom.app B ≫
        fst B (ordinalGroupoidNerve.obj n) =
      coherentNerveRealization.map (externalProjection B n) ≫ verticallyDiscreteRealizationIso.hom.app B := by
  let R := coherentNerveRealization.{u}
  let f := SimplexCategory.isTerminalZero.from n
  have h : R.map ((externalStandardSimplexFunctors.map f).app B) ≫
      (coherentNerveRealizationExternalStandardSimplexFunctorsIso.app ⦋0⦌).hom.app B =
    (coherentNerveRealizationExternalStandardSimplexFunctorsIso.app n).hom.app B ≫
      B ◁ ordinalGroupoidNerve.map f :=
    NatTrans.congr_app (coherentNerveRealizationExternalStandardSimplexFunctorsIso.hom.naturality f) B
  rw [← CartesianMonoidalCategory.whiskerLeft_fst B (ordinalGroupoidNerve.map f),
    ← reassoc_of% h, coherentNerveRealizationExternalStandardSimplexFunctorsIso_app,
    externalRealization_zero_fst, ← R.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem compareOnProductRepresentables_fst (K : SSet.{u})
    (p : SimplexCategory × SimplexCategory) :
    (compareOnProductRepresentables K).hom.app p ≫
        fst K (coherentNerveRealization.obj (productRepresentable.obj p)) =
      coherentNerveRealization.map (fst (verticallyDiscrete.obj K) (productRepresentable.obj p)) ≫
        verticallyDiscreteRealizationIso.hom.app K := by
  let D := SSet.stdSimplex.{u}.obj p.1
  let I := ordinalGroupoidNerve.{u}.obj p.2
  let E := externalStandardSimplexFunctors.{u}.obj p.2
  let R := coherentNerveRealization.{u}
  let e := coherentNerveRealizationExternalStandardSimplexFunctorsIso.{u}.app p.2
  have hσ : (tensorProductRepresentableIso K).hom.app p ≫
        externalProjection (K ⊗ D) p.2 ≫ verticallyDiscrete.map (fst K D) =
      fst (verticallyDiscrete.obj K) (productRepresentable.obj p) := by
    ext m d x
    change (((externalProjection (K ⊗ D) p.2).app m).app d ((x.1, x.2.1), x.2.2)).1 = x.1
    rw [externalProjection_app]
  have hρ : verticallyDiscreteRealizationIso.hom.app (K ⊗ D) ≫ fst K D =
      R.map (verticallyDiscrete.map (fst K D)) ≫ verticallyDiscreteRealizationIso.hom.app K :=
    (verticallyDiscreteRealizationIso.hom.naturality (fst K D)).symm
  have hπ : K ◁ e.inv.app D ≫ fst K (R.obj (E.obj D)) = fst K (D ⊗ I) :=
    CartesianMonoidalCategory.whiskerLeft_fst K (e.inv.app D)
  have hα : (α_ K D I).hom ≫ fst K (D ⊗ I) = fst (K ⊗ D) I ≫ fst K D :=
    CartesianMonoidalCategory.associator_hom_fst K D I
  have he : e.hom.app (K ⊗ D) ≫ fst (K ⊗ D) I =
      R.map (externalProjection (K ⊗ D) p.2) ≫ verticallyDiscreteRealizationIso.hom.app (K ⊗ D) :=
    externalRealization_fst (K ⊗ D) p.2
  simp only [compareOnProductRepresentables, Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom,
    whiskerRight_app, productWeightsAssocIso, Iso.symm_hom, ← Iso.app_hom, ← Iso.app_inv,
    realizeExternalRepresentables_app]
  change (R.map ((tensorProductRepresentableIso K).hom.app p) ≫
      e.hom.app (K ⊗ D) ≫ (α_ K D I).hom ≫ K ◁ e.inv.app D) ≫ fst K (R.obj (E.obj D)) =
    R.map (fst (verticallyDiscrete.obj K) (productRepresentable.obj p)) ≫
      verticallyDiscreteRealizationIso.hom.app K
  simp only [Category.assoc, hπ, hα, reassoc_of% he, hρ]
  rw [← R.map_comp_assoc, ← R.map_comp_assoc, Category.assoc, hσ]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def canonicalRealizationProjection (K : SSet.{u}) :
    projectionSource K ⟶ projectionTarget K where
  app X := lift
    (coherentNerveRealization.map (fst (verticallyDiscrete.obj K) X) ≫
      verticallyDiscreteRealizationIso.hom.app K)
    (coherentNerveRealization.map (snd (verticallyDiscrete.obj K) X))
  naturality X Y f := by
    let R := coherentNerveRealization.{u}
    let dK := verticallyDiscrete.obj K
    change R.map (dK ◁ f) ≫ lift
        (R.map (fst dK Y) ≫ verticallyDiscreteRealizationIso.hom.app K) (R.map (snd dK Y)) =
      lift (R.map (fst dK X) ≫ verticallyDiscreteRealizationIso.hom.app K)
        (R.map (snd dK X)) ≫ K ◁ R.map f
    apply CartesianMonoidalCategory.hom_ext
    · change _ ≫ fst K (R.obj Y) = _ ≫ fst K (R.obj Y)
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_fst, ← R.map_comp_assoc]
    · change _ ≫ snd K (R.obj Y) = _ ≫ snd K (R.obj Y)
      have hX : lift (R.map (fst dK X) ≫ verticallyDiscreteRealizationIso.hom.app K)
          (R.map (snd dK X)) ≫ snd K (R.obj X) = R.map (snd dK X) :=
        CartesianMonoidalCategory.lift_snd _ _
      have hY : lift (R.map (fst dK Y) ≫ verticallyDiscreteRealizationIso.hom.app K)
          (R.map (snd dK Y)) ≫ snd K (R.obj Y) = R.map (snd dK Y) :=
        CartesianMonoidalCategory.lift_snd _ _
      simp only [Category.assoc, hY, CartesianMonoidalCategory.whiskerLeft_snd,
        reassoc_of% hX, ← R.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem projectionIso_hom_eq_canonical (K : SSet.{u}) :
    (coherentNerveRealizationProjectionIso K).hom = canonicalRealizationProjection K := by
  apply hom_ext_on_productRepresentables K
  intro p
  rw [projectionIso_hom_app_productRepresentable]
  apply CartesianMonoidalCategory.hom_ext
  · exact (compareOnProductRepresentables_fst K p).trans
      (CartesianMonoidalCategory.lift_fst _ _).symm
  · exact (compareOnProductRepresentables_snd K p).trans
      (CartesianMonoidalCategory.lift_snd _ _).symm

/-- The first projection of the coherent realization comparison is the
realization of the first projection followed by vertical-discrete recovery. -/
theorem coherentNerveRealizationProjectionIso_hom_app_fst (K : SSet.{u})
    (X : SimplicialObject SSet.{u}) :
    (coherentNerveRealizationProjectionIso K).hom.app X ≫ fst K (coherentNerveRealization.obj X) =
      coherentNerveRealization.map (fst (verticallyDiscrete.obj K) X) ≫
        verticallyDiscreteRealizationIso.hom.app K := by
  rw [projectionIso_hom_eq_canonical]
  exact CartesianMonoidalCategory.lift_fst _ _

/-- The second projection of the coherent realization comparison is the
realization of the second projection. -/
theorem coherentNerveRealizationProjectionIso_hom_app_snd (K : SSet.{u})
    (X : SimplicialObject SSet.{u}) :
    (coherentNerveRealizationProjectionIso K).hom.app X ≫ snd K (coherentNerveRealization.obj X) =
      coherentNerveRealization.map (snd (verticallyDiscrete.obj K) X) := by
  rw [projectionIso_hom_eq_canonical]
  exact CartesianMonoidalCategory.lift_snd _ _

/-- The coherent nerve commutes with ambient simplicial cotensors, viewed as
exponentials by the vertically discrete weight on the simplicial-space side. -/
noncomputable def coherentNerveCotensorIso (K : SSet.{u}) :
    coherentNerve ⋙ ihom (verticallyDiscrete.obj K) ≅ ihom K ⋙ coherentNerve :=
  (((ihom.adjunction (verticallyDiscrete.obj K)).comp coherentNerveAdjunction).ofNatIsoLeft
    (coherentNerveRealizationProjectionIso K)).rightAdjointUniq
      (coherentNerveAdjunction.comp (ihom.adjunction K))

private noncomputable def coherentNerveProductIso (K H : SSet.{u}) :
    coherentNerve.obj (K ⊗ H) ≅ coherentNerve.obj K ⊗ coherentNerve.obj H := by
  letI := coherentNerveAdjunction.{u}.rightAdjoint_preservesLimits
  exact CartesianMonoidalCategory.prodComparisonIso coherentNerve K H

/-- Evaluation on the coherent nerve of a simplicial cotensor, using the
vertically discrete weight and the actual product comparison of the nerve. -/
noncomputable def coherentNerveCotensorEvaluation (K B : SSet.{u}) :
    verticallyDiscrete.obj K ⊗ coherentNerve.obj ((ihom K).obj B) ⟶ coherentNerve.obj B :=
  let H := (ihom K).obj B
  lift (fst (verticallyDiscrete.obj K) (coherentNerve.obj H) ≫
      coherentNerveAdjunction.homEquiv _ _ (verticallyDiscreteRealizationIso.hom.app K))
    (snd (verticallyDiscrete.obj K) (coherentNerve.obj H)) ≫
    (coherentNerveProductIso K H).inv ≫ coherentNerve.map ((ihom.ev K).app B)

private theorem rightAdjointUniq_inv_ofNatIsoLeft_counit
    {C D : Type*} [Category* C] [Category* D] {L L' : C ⥤ D} {F F' : D ⥤ C}
    (a : L ⊣ F) (b : L' ⊣ F') (e : L ≅ L') (Y : D) :
    L.map (((a.ofNatIsoLeft e).rightAdjointUniq b).inv.app Y) ≫ a.counit.app Y =
      e.hom.app (F'.obj Y) ≫ b.counit.app Y := by
  let i := ((a.ofNatIsoLeft e).rightAdjointUniq b).inv.app Y
  have h := Adjunction.rightAdjointUniq_hom_app_counit b (a.ofNatIsoLeft e) Y
  change L'.map i ≫ e.inv.app (F.obj Y) ≫ a.counit.app Y = b.counit.app Y at h
  rw [e.inv.naturality_assoc i] at h
  rw [← cancel_epi (e.inv.app (F'.obj Y)), Iso.inv_hom_id_app_assoc]
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveCotensorProductMate (K H : SSet.{u}) :
    coherentNerveAdjunction.homEquiv (verticallyDiscrete.obj K ⊗ coherentNerve.obj H) (K ⊗ H)
        ((coherentNerveRealizationProjectionIso K).hom.app (coherentNerve.obj H) ≫
          K ◁ coherentNerveAdjunction.counit.app H) =
      lift (fst (verticallyDiscrete.obj K) (coherentNerve.obj H) ≫
          coherentNerveAdjunction.homEquiv _ _ (verticallyDiscreteRealizationIso.hom.app K))
        (snd (verticallyDiscrete.obj K) (coherentNerve.obj H)) ≫ (coherentNerveProductIso K H).inv := by
  let R := coherentNerveRealization.{u}
  let N := coherentNerve.{u}
  let dK := verticallyDiscrete.obj K
  let a := coherentNerveAdjunction.{u}
  let e := coherentNerveProductIso K H
  let p := (coherentNerveRealizationProjectionIso K).hom.app (N.obj H)
  let z := lift (fst dK (N.obj H) ≫ a.homEquiv _ _ (verticallyDiscreteRealizationIso.hom.app K))
    (snd dK (N.obj H))
  have h₁ : (p ≫ K ◁ a.counit.app H) ≫ fst K H =
      R.map (fst dK (N.obj H)) ≫ verticallyDiscreteRealizationIso.hom.app K := by
    have hπ : K ◁ a.counit.app H ≫ fst K H = fst K (R.obj (N.obj H)) :=
      CartesianMonoidalCategory.whiskerLeft_fst K (a.counit.app H)
    exact (Category.assoc _ _ _).trans
      ((congrArg (p ≫ ·) hπ).trans (coherentNerveRealizationProjectionIso_hom_app_fst K (N.obj H)))
  have h₂ : (p ≫ K ◁ a.counit.app H) ≫ snd K H =
      R.map (snd dK (N.obj H)) ≫ a.counit.app H := by
    rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
    exact congrArg (· ≫ a.counit.app H) (coherentNerveRealizationProjectionIso_hom_app_snd K (N.obj H))
  change a.homEquiv _ _ (p ≫ K ◁ a.counit.app H) = z ≫ e.inv
  apply (cancel_mono e.hom).1
  rw [Category.assoc, e.inv_hom_id]
  refine Eq.trans ?_ (Category.comp_id z).symm
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc]
    change a.homEquiv _ _ (p ≫ K ◁ a.counit.app H) ≫
        (e.hom ≫ fst (N.obj K) (N.obj H)) = z ≫ fst (N.obj K) (N.obj H)
    have he : e.hom ≫ fst (N.obj K) (N.obj H) = N.map (fst K H) :=
      CartesianMonoidalCategory.prodComparison_fst N K H
    rw [he, ← a.homEquiv_naturality_right, h₁,
      a.homEquiv_naturality_left]
    exact (CartesianMonoidalCategory.lift_fst _ _).symm
  · rw [Category.assoc]
    change a.homEquiv _ _ (p ≫ K ◁ a.counit.app H) ≫
        (e.hom ≫ snd (N.obj K) (N.obj H)) = z ≫ snd (N.obj K) (N.obj H)
    have he : e.hom ≫ snd (N.obj K) (N.obj H) = N.map (snd K H) :=
      CartesianMonoidalCategory.prodComparison_snd N K H
    rw [he, ← a.homEquiv_naturality_right, h₂,
      a.homEquiv_naturality_left]
    have hId : a.homEquiv (N.obj H) H (a.counit.app H) = 𝟙 (N.obj H) := by
      apply (a.homEquiv _ _).symm.injective
      rw [Equiv.symm_apply_apply, Adjunction.homEquiv_symm_apply]
      change a.counit.app H = R.map (𝟙 (N.obj H)) ≫ a.counit.app H
      rw [R.map_id, Category.id_comp]
    rw [hId, Category.comp_id]
    exact (CartesianMonoidalCategory.lift_snd _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the coherent nerve cotensor comparison uncurries to the
canonical evaluation through the nerve's Cartesian product comparison. -/
theorem coherentNerveCotensorIso_inv_app_uncurry (K B : SSet.{u}) :
    uncurry ((coherentNerveCotensorIso K).inv.app B) = coherentNerveCotensorEvaluation K B := by
  let a := coherentNerveAdjunction.{u}
  let H := (ihom K).obj B
  let dK := verticallyDiscrete.obj K
  let p := (coherentNerveRealizationProjectionIso K).hom.app (coherentNerve.obj H)
  have h := rightAdjointUniq_inv_ofNatIsoLeft_counit ((ihom.adjunction dK).comp a)
    (a.comp (ihom.adjunction K)) (coherentNerveRealizationProjectionIso K) B
  simp only [Adjunction.comp_counit_app] at h
  change coherentNerveRealization.map (dK ◁ (coherentNerveCotensorIso K).inv.app B) ≫
      coherentNerveRealization.map ((ihom.ev dK).app (coherentNerve.obj B)) ≫ a.counit.app B =
    p ≫ K ◁ a.counit.app H ≫ (ihom.ev K).app B at h
  rw [← coherentNerveRealization.map_comp_assoc, ← uncurry_eq] at h
  calc
    _ = a.homEquiv _ _ (coherentNerveRealization.map
        (uncurry ((coherentNerveCotensorIso K).inv.app B)) ≫ a.counit.app B) :=
      ((a.homEquiv (dK ⊗ coherentNerve.obj H) B).apply_symm_apply
        (uncurry ((coherentNerveCotensorIso K).inv.app B))).symm
    _ = a.homEquiv _ _ ((p ≫ K ◁ a.counit.app H) ≫ (ihom.ev K).app B) :=
      congrArg _ (h.trans (Category.assoc _ _ _).symm)
    _ = _ := by
      rw [a.homEquiv_naturality_right]
      exact (congrArg (· ≫ coherentNerve.map ((ihom.ev K).app B))
        (coherentNerveCotensorProductMate K H)).trans (Category.assoc _ _ _)

section

local instance : PreservesLimits coherentNerve.{u} :=
  coherentNerveAdjunction.rightAdjoint_preservesLimits

set_option backward.isDefEq.respectTransparency false in
/-- The inverse cotensor comparison first applies the nerve's canonical
exponential comparison, then restricts along the adjunct of weight recovery. -/
theorem coherentNerveCotensorIso_inv_app_eq_expComparison (K B : SSet.{u}) :
    (coherentNerveCotensorIso K).inv.app B =
      (expComparison coherentNerve K).app B ≫
        (pre (coherentNerveAdjunction.homEquiv _ _
          (verticallyDiscreteRealizationIso.hom.app K))).app (coherentNerve.obj B) := by
  apply MonoidalClosed.uncurry_injective
  rw [coherentNerveCotensorIso_inv_app_uncurry, uncurry_pre_app, uncurry_expComparison]
  let H := (ihom K).obj B
  let j : verticallyDiscrete.obj K ⟶ coherentNerve.obj K :=
    coherentNerveAdjunction.homEquiv _ _ (verticallyDiscreteRealizationIso.hom.app K)
  have hPair : lift (fst (verticallyDiscrete.obj K) (coherentNerve.obj H) ≫ j)
      (snd (verticallyDiscrete.obj K) (coherentNerve.obj H)) = j ▷ coherentNerve.obj H := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerRight_fst]
    · rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerRight_snd]
  have hInv : inv (CartesianMonoidalCategory.prodComparison coherentNerve K H) =
      (coherentNerveProductIso K H).inv := by
    apply IsIso.inv_eq_of_hom_inv_id
    exact (coherentNerveProductIso K H).hom_inv_id
  change lift (fst (verticallyDiscrete.obj K) (coherentNerve.obj H) ≫ j)
    (snd (verticallyDiscrete.obj K) (coherentNerve.obj H)) ≫
      (coherentNerveProductIso K H).inv ≫ coherentNerve.map ((ihom.ev K).app B) =
    j ▷ coherentNerve.obj H ≫ inv (CartesianMonoidalCategory.prodComparison coherentNerve K H) ≫
      coherentNerve.map ((ihom.ev K).app B)
  rw [hPair, hInv]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse cotensor comparison commutes with restriction along a map of
simplicial weights. Both precomposition maps are the actual internal-hom maps. -/
theorem coherentNerveCotensorIso_inv_app_natural_weight {K L : SSet.{u}}
    (k : K ⟶ L) (B : SSet.{u}) :
    coherentNerve.map ((pre k).app B) ≫ (coherentNerveCotensorIso K).inv.app B =
      (coherentNerveCotensorIso L).inv.app B ≫
        (pre (verticallyDiscrete.map k)).app (coherentNerve.obj B) := by
  let a := coherentNerveAdjunction.{u}
  let j (M : SSet.{u}) : verticallyDiscrete.obj M ⟶ coherentNerve.obj M :=
    a.homEquiv _ _ (verticallyDiscreteRealizationIso.hom.app M)
  have hWeight : verticallyDiscrete.map k ≫ j L = j K ≫ coherentNerve.map k := by
    dsimp only [j]
    rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_right]
    exact congrArg (a.homEquiv _ _) (verticallyDiscreteRealizationIso.hom.naturality k)
  have hPre : (pre (coherentNerve.map k)).app (coherentNerve.obj B) ≫
      (pre (j K)).app (coherentNerve.obj B) =
      (pre (j L)).app (coherentNerve.obj B) ≫
        (pre (verticallyDiscrete.map k)).app (coherentNerve.obj B) := by
    simp only [← NatTrans.comp_app, ← pre_map, hWeight]
  have hExp := congrArg (fun t => t.app B) (expComparison_whiskerLeft coherentNerve k)
  change (expComparison coherentNerve L).app B ≫
      (pre (coherentNerve.map k)).app (coherentNerve.obj B) =
      coherentNerve.map ((pre k).app B) ≫ (expComparison coherentNerve K).app B at hExp
  rw [coherentNerveCotensorIso_inv_app_eq_expComparison K B,
    coherentNerveCotensorIso_inv_app_eq_expComparison L B]
  change coherentNerve.map ((pre k).app B) ≫
      (expComparison coherentNerve K).app B ≫ (pre (j K)).app (coherentNerve.obj B) =
    ((expComparison coherentNerve L).app B ≫ (pre (j L)).app (coherentNerve.obj B)) ≫
      (pre (verticallyDiscrete.map k)).app (coherentNerve.obj B)
  rw [← Category.assoc, ← hExp, Category.assoc, hPre, ← Category.assoc]

end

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
/-- Uncurrying the coherent nerve mapping-space comparison on a family
realizes its adjunct and applies the counit. The inverse realization tensor
comparison places the parameter on the right of the realized source. -/
theorem coherentNerveMappingSpaceIso_hom_app_uncurry
    (X : SimplicialObject SSet.{u}) {K B : SSet.{u}}
    (w : K ⟶ rowZero.obj ((ihom X).obj (coherentNerve.obj B))) :
    uncurry (w ≫ (coherentNerveMappingSpaceIso X).hom.app B) =
      (β_ K (coherentNerveRealization.obj X)).inv ≫
        (coherentNerveRealizationProjectionIso K).inv.app X ≫
        coherentNerveRealization.map ((β_ X (verticallyDiscrete.obj K)).inv) ≫
        coherentNerveRealization.map
          (uncurry ((verticallyDiscreteAdjRowZero.homEquiv K _).symm w)) ≫
        coherentNerveAdjunction.counit.app B := by
  let a := mappingSourceAdj X
  let b := mappingTargetAdj X
  let e := realizationTensorLeftIso X
  have hMate : (b.homEquiv K B).symm (w ≫ (coherentNerveMappingSpaceIso X).hom.app B) =
      e.inv.app K ≫ (a.homEquiv K B).symm w := by
    rw [coherentNerveMappingSpaceIso_hom_eq_mate, b.homEquiv_naturality_left_symm]
    rw [Adjunction.homEquiv_symm_apply, conjugateEquiv_counit]
    change (tensorLeft (coherentNerveRealization.obj X)).map w ≫ e.inv.app _ ≫ a.counit.app B = _
    rw [e.inv.naturality_assoc]
    rfl
  have hSource : (a.homEquiv K B).symm w =
      coherentNerveRealization.map
        (uncurry ((verticallyDiscreteAdjRowZero.homEquiv K _).symm w)) ≫
      coherentNerveAdjunction.counit.app B := by
    change (((verticallyDiscreteAdjRowZero.comp (ihom.adjunction X)).comp
      coherentNerveAdjunction).homEquiv K B).symm w = _
    rw [Adjunction.comp_homEquiv]
    change (coherentNerveAdjunction.homEquiv _ B).symm
      (((verticallyDiscreteAdjRowZero.comp (ihom.adjunction X)).homEquiv K
        (coherentNerve.obj B)).symm w) = _
    rw [Adjunction.homEquiv_symm_apply, Adjunction.comp_homEquiv]
    rfl
  change (b.homEquiv K B).symm (w ≫ (coherentNerveMappingSpaceIso X).hom.app B) = _
  rw [hMate, hSource]
  simp only [e, realizationTensorLeftIso, NatIso.ofComponents_inv_app, Iso.trans_inv,
    coherentNerveRealization.mapIso_inv, Category.assoc]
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

-- Both actual projections with a walking arrow weight and a vertical boundary in the source.
example :
    let K := (Δ[1] : SSet.{u})
    let X := verticallyDiscrete.obj K ⊗ (Functor.const SimplexCategoryᵒᵖ).obj (∂Δ[1] : SSet.{u})
    ((coherentNerveRealizationProjectionIso K).hom.app X ≫ fst K (coherentNerveRealization.obj X) =
      coherentNerveRealization.map (fst (verticallyDiscrete.obj K) X) ≫
        verticallyDiscreteRealizationIso.hom.app K) ∧
    ((coherentNerveRealizationProjectionIso K).hom.app X ≫ snd K (coherentNerveRealization.obj X) =
      coherentNerveRealization.map (snd (verticallyDiscrete.obj K) X)) :=
  ⟨coherentNerveRealizationProjectionIso_hom_app_fst _ _,
    coherentNerveRealizationProjectionIso_hom_app_snd _ _⟩

-- Evaluation commutes with a nonconstant face of the target for a walking-arrow weight.
example :
    let K := (Δ[1] : SSet.{u})
    let f := SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 3))
    verticallyDiscrete.obj K ◁ (ihom K ⋙ coherentNerve).map f ≫ coherentNerveCotensorEvaluation K Δ[2] =
      coherentNerveCotensorEvaluation K Δ[1] ≫ coherentNerve.map f := by
  dsimp only
  rw [← coherentNerveCotensorIso_inv_app_uncurry Δ[1] Δ[2],
    ← coherentNerveCotensorIso_inv_app_uncurry Δ[1] Δ[1], ← uncurry_natural_left, ← uncurry_natural_right]
  exact congrArg uncurry ((coherentNerveCotensorIso Δ[1]).inv.naturality _)

-- Restrict a triangular weight to a nonconstant face, keeping a triangular target.
example :
    let k := SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 3))
    coherentNerve.map ((pre k).app Δ[2]) ≫ (coherentNerveCotensorIso Δ[1]).inv.app Δ[2] =
      (coherentNerveCotensorIso Δ[2]).inv.app Δ[2] ≫
        (pre (verticallyDiscrete.map k)).app (coherentNerve.obj Δ[2]) :=
  coherentNerveCotensorIso_inv_app_natural_weight _ _

-- A walking-arrow parameter selects a nonconstant face, independently of the source.
example (X : SimplicialObject SSet.{u}) :
    let K := (Δ[1] : SSet.{u})
    let k := SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 3))
    let j : verticallyDiscrete.obj K ⟶ coherentNerve.obj K :=
      coherentNerveAdjunction.homEquiv _ _ (verticallyDiscreteRealizationIso.hom.app K)
    let p := snd X (verticallyDiscrete.obj K) ≫ j ≫ coherentNerve.map k
    let w := verticallyDiscreteAdjRowZero.homEquiv K _ (curry p)
    uncurry (w ≫ (coherentNerveMappingSpaceIso X).hom.app Δ[2]) =
      snd (coherentNerveRealization.obj X) K ≫ k := by
  intro K k j p w
  let R := coherentNerveRealization.{u}
  let a := coherentNerveAdjunction.{u}
  let P := coherentNerveRealizationProjectionIso K
  have hCounit : R.map j ≫ a.counit.app K = verticallyDiscreteRealizationIso.hom.app K := by
    exact (a.homEquiv _ _).symm_apply_apply _
  have hNatural : R.map (coherentNerve.map k) ≫ a.counit.app Δ[2] = a.counit.app K ≫ k :=
    a.counit.naturality k
  have hParameter : R.map ((β_ X (verticallyDiscrete.obj K)).inv) ≫ R.map p ≫
      a.counit.app Δ[2] = P.hom.app X ≫ fst K (R.obj X) ≫ k := by
    rw [← R.map_comp_assoc]
    dsimp only [p]
    rw [← Category.assoc, CartesianMonoidalCategory.braiding_inv_snd]
    simp only [R.map_comp, Category.assoc]
    rw [hNatural, reassoc_of% hCounit, ← reassoc_of% (coherentNerveRealizationProjectionIso_hom_app_fst K X)]
  dsimp only [w]
  rw [coherentNerveMappingSpaceIso_hom_app_uncurry, Equiv.symm_apply_apply, uncurry_curry]
  change (β_ K (R.obj X)).inv ≫ P.inv.app X ≫
    R.map ((β_ X (verticallyDiscrete.obj K)).inv) ≫ R.map p ≫ a.counit.app Δ[2] = _
  rw [hParameter, Iso.inv_hom_id_app_assoc, CartesianMonoidalCategory.braiding_inv_fst_assoc]

end LeanFormalizations.CompleteSegalSpaces
