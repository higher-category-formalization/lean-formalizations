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
comparison to all simplicial spaces.

Taking right adjoints gives the coherent nerve comparison for simplicial
cotensors. These are the ambient calculations in Riehl–Verity, *Elements of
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

/-- The coherent nerve commutes with ambient simplicial cotensors, viewed as
exponentials by the vertically discrete weight on the simplicial-space side. -/
noncomputable def coherentNerveCotensorIso (K : SSet.{u}) :
    coherentNerve ⋙ ihom (verticallyDiscrete.obj K) ≅ ihom K ⋙ coherentNerve :=
  (((ihom.adjunction (verticallyDiscrete.obj K)).comp coherentNerveAdjunction).ofNatIsoLeft
    (coherentNerveRealizationProjectionIso K)).rightAdjointUniq
      (coherentNerveAdjunction.comp (ihom.adjunction K))

-- The horizontal boundary of the walking arrow contributes two separate points.
noncomputable example :
    let X := verticallyDiscrete.obj ((SSet.boundary.{0} 1 : (Δ[1] : SSet.{0}).Subcomplex) : SSet.{0})
    coherentNerveRealization.obj (verticallyDiscrete.obj (Δ[1] : SSet.{0}) ⊗ X) ≅
      (Δ[1] : SSet.{0}) ⊗ coherentNerveRealization.obj X :=
  (coherentNerveRealizationProjectionIso Δ[1]).app _

end LeanFormalizations.CompleteSegalSpaces
