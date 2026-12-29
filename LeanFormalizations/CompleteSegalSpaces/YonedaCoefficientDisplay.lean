module

public import LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction

/-!
# Yoneda evaluation in the pulled-back coefficient display

A map over the base is a section of the coefficient pulled back along its
argument diagram. The comparison of the actual vertical section spaces preserves
application at a marked point, in particular the identity of a join representable.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

open ReedySliceRestriction (family family_comp)

variable {A E X : BisimplicialSet.{u}}

private abbrev objectLevel : BisimplicialSet.{u} ⥤ SSet.{u} :=
  (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)

private theorem isPullback_atReindexedPoint (p : E ⟶ X) (r : A ⟶ X)
    (F : BisimplicialSet.{u} ⥤ SSet.{u}) [PreservesLimit (cospan p r) F]
    (z : (Δ[0] : SSet.{u}) ⟶ F.obj A) :
    IsPullback
      (pullback.fst (F.map (pullback.snd p r)) z ≫ F.map (pullback.fst p r))
      (pullback.snd (F.map (pullback.snd p r)) z) (F.map p) (z ≫ F.map r) :=
  (IsPullback.of_hasPullback (F.map (pullback.snd p r)) z).paste_horiz
    (F.map_isPullback (IsPullback.of_hasPullback p r))

private theorem sectionDisplayPullback (p : E ⟶ X) (r : A ⟶ X) :
    IsPullback
      (pullback.fst (((ihom A).map (pullback.snd p r)).app (op ⦋0⦌))
          (verticalDiagramPoint (𝟙 A)) ≫ ((ihom A).map (pullback.fst p r)).app (op ⦋0⦌))
      (pullback.snd (((ihom A).map (pullback.snd p r)).app (op ⦋0⦌)) (verticalDiagramPoint (𝟙 A)))
      (((ihom A).map p).app (op ⦋0⦌)) (verticalDiagramPoint r) := by
  have h := isPullback_atReindexedPoint p r (ihom A ⋙ objectLevel) (verticalDiagramPoint (𝟙 A))
  change IsPullback _ _ _ (verticalDiagramPoint (𝟙 A) ≫ ((ihom A).map r).app (op ⦋0⦌)) at h
  rwa [verticalPoint_comp, diagramMapPoint_postcompose, Category.id_comp] at h

/-- Sections over the argument diagram are the vertical families of maps into the coefficient. -/
noncomputable def reindexedCoefficientSectionsIso (p : E ⟶ X) (r : A ⟶ X) :
    verticalSliceMappingSpace (pullback.snd p r) (𝟙 A) ≅ verticalSliceMappingSpace p r :=
  (sectionDisplayPullback p r).isoPullback

/-- The section comparison forgets to the first projection of the display. -/
@[reassoc]
theorem reindexedCoefficientSectionsIso_hom_fst (p : E ⟶ X) (r : A ⟶ X) :
    (reindexedCoefficientSectionsIso p r).hom ≫
        pullback.fst (((ihom A).map p).app (op ⦋0⦌)) (verticalDiagramPoint r) =
      pullback.fst (((ihom A).map (pullback.snd p r)).app (op ⦋0⦌))
        (verticalDiagramPoint (𝟙 A)) ≫ ((ihom A).map (pullback.fst p r)).app (op ⦋0⦌) :=
  (sectionDisplayPullback p r).isoPullback_hom_fst

/-- On any vertical parameter the comparison projects the uncurried family. -/
theorem reindexedCoefficientSectionsIso_family (p : E ⟶ X) (r : A ⟶ X) {K : SSet.{u}}
    (s : K ⟶ verticalSliceMappingSpace (pullback.snd p r) (𝟙 A)) :
    family p r (s ≫ (reindexedCoefficientSectionsIso p r).hom) =
      family (pullback.snd p r) (𝟙 A) s ≫ pullback.fst p r := by
  change verticalMappingFamilyEquiv A E K
      ((s ≫ (reindexedCoefficientSectionsIso p r).hom) ≫ pullback.fst _ _) =
    verticalMappingFamilyEquiv A _ K (s ≫ pullback.fst _ _) ≫ pullback.fst p r
  rw [Category.assoc, reindexedCoefficientSectionsIso_hom_fst, ← Category.assoc s,
    verticalMappingFamilyEquiv_postcompose]

/-- The inverse lifts the actual uncurried family through the dependent display. -/
theorem reindexedCoefficientSectionsIso_inv_family (p : E ⟶ X) (r : A ⟶ X) {K : SSet.{u}}
    (s : K ⟶ verticalSliceMappingSpace p r) :
    family (pullback.snd p r) (𝟙 A) (s ≫ (reindexedCoefficientSectionsIso p r).inv) =
      pullback.lift (family p r s) (fst A (verticalParameter K)) (family_comp p r s) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, ← reindexedCoefficientSectionsIso_family, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · rw [family_comp, Category.comp_id, pullback.lift_snd]

private theorem pointDisplayPullback (p : E ⟶ X) (r : A ⟶ X) (i : vertexObject ⟶ A) :
    IsPullback
      (pullback.fst ((pullback.snd p r).app (op ⦋0⦌)) (verticalPoint (i ≫ 𝟙 A)) ≫
        (pullback.fst p r).app (op ⦋0⦌))
      (pullback.snd ((pullback.snd p r).app (op ⦋0⦌)) (verticalPoint (i ≫ 𝟙 A)))
      (p.app (op ⦋0⦌)) (verticalPoint (i ≫ r)) := by
  have h := isPullback_atReindexedPoint p r objectLevel (verticalPoint (i ≫ 𝟙 A))
  change IsPullback _ _ _ (verticalPoint (i ≫ 𝟙 A) ≫ r.app (op ⦋0⦌)) at h
  rwa [verticalPoint_comp, Category.comp_id] at h

/-- The strict value fiber is the original coefficient fiber at the image point. -/
noncomputable def reindexedCoefficientPointFiberIso (p : E ⟶ X) (r : A ⟶ X) (i : vertexObject ⟶ A) :
    pullback ((pullback.snd p r).app (op ⦋0⦌)) (verticalPoint (i ≫ 𝟙 A)) ≅
      pullback (p.app (op ⦋0⦌)) (verticalPoint (i ≫ r)) :=
  (pointDisplayPullback p r i).isoPullback

/-- The value comparison forgets to the first projection of the display. -/
@[reassoc]
theorem reindexedCoefficientPointFiberIso_hom_fst (p : E ⟶ X) (r : A ⟶ X) (i : vertexObject ⟶ A) :
    (reindexedCoefficientPointFiberIso p r i).hom ≫ pullback.fst (p.app (op ⦋0⦌)) (verticalPoint (i ≫ r)) =
      pullback.fst ((pullback.snd p r).app (op ⦋0⦌)) (verticalPoint (i ≫ 𝟙 A)) ≫
        (pullback.fst p r).app (op ⦋0⦌) :=
  (pointDisplayPullback p r i).isoPullback_hom_fst

/-- Application at the specified point commutes with the comparison of coefficient displays. -/
@[reassoc]
theorem reindexedCoefficientSectionsIso_evaluation (p : E ⟶ X) (r : A ⟶ X) (i : vertexObject ⟶ A) :
    verticalSlicePointEvaluation (pullback.snd p r) (𝟙 A) i ≫ (reindexedCoefficientPointFiberIso p r i).hom =
      (reindexedCoefficientSectionsIso p r).hom ≫ verticalSlicePointEvaluation p r i := by
  apply pullback.hom_ext
  · have h : ((ihom A).map (pullback.fst p r)).app (op ⦋0⦌) ≫ (evaluationAtPoint i E).app (op ⦋0⦌) =
        (evaluationAtPoint i (pullback p r)).app (op ⦋0⦌) ≫ (pullback.fst p r).app (op ⦋0⦌) :=
      NatTrans.congr_app (evaluationAtPoint_natural i (pullback.fst p r)) _
    simp only [Category.assoc, reindexedCoefficientPointFiberIso_hom_fst, verticalSlicePointEvaluation,
      pullback.lift_fst, pullback.lift_fst_assoc, reindexedCoefficientSectionsIso_hom_fst_assoc, h]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Identify the value fiber at the identity with the original fiber at the vertex. -/
noncomputable def covariantCoefficientIdentityFiberIso (p : E ⟶ X) (a : Vertex X) :
    pullback ((pullback.snd p (covariantRepresentableProjection X a)).app (op ⦋0⦌))
        (verticalPoint (covariantRepresentableIdentityMap X a ≫ 𝟙 _)) ≅
      pullback (p.app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) :=
  reindexedCoefficientPointFiberIso p (covariantRepresentableProjection X a)
    (covariantRepresentableIdentityMap X a) ≪≫
      eqToIso (congrArg
        (fun z : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌) => pullback (p.app (op ⦋0⦌)) z)
        (covariantRepresentableIdentityMap_projection X a))

/-- Application in the pulled-back coefficient at the identity gives the original Yoneda evaluation. -/
theorem reindexedCoefficientSectionsIso_covariantYonedaEvaluation (p : E ⟶ X) (a : Vertex X) :
    verticalSlicePointEvaluation (pullback.snd p (covariantRepresentableProjection X a)) (𝟙 _)
        (covariantRepresentableIdentityMap X a) ≫ (covariantCoefficientIdentityFiberIso p a).hom =
      (reindexedCoefficientSectionsIso p (covariantRepresentableProjection X a)).hom ≫
        covariantYonedaEvaluation p a := by
  simp only [covariantCoefficientIdentityFiberIso, Iso.trans_hom, eqToIso.hom, covariantYonedaEvaluation,
    ← Category.assoc, reindexedCoefficientSectionsIso_evaluation]

end LeanFormalizations.CompleteSegalSpaces
