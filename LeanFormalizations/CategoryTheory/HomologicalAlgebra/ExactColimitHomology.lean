module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

import Mathlib.CategoryTheory.Abelian.FunctorCategory

public section

open CategoryTheory Limits

namespace LeanFormalizations.HomologicalAlgebra

noncomputable section

variable {C J : Type*} [Category* C] [Category* J] [Abelian C]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

private def evaluationToColim (j : J) : (evaluation J C).obj j ⟶ colim where
  app X := colimit.ι X j
  naturality X Y f := by simp

local notation "E" => ShortComplex.functorEquivalence J C

set_option backward.defeqAttrib.useBackward true in
private def shortComplexColimitCocone (S : ShortComplex (J ⥤ C)) :
    Cocone ((E).functor.obj S) where
  pt := S.map colim
  ι :=
    { app j := S.mapNatTrans (evaluationToColim j)
      naturality j k f := by
        change S.mapNatTrans ((evaluation J C).map f) ≫ S.mapNatTrans (evaluationToColim k) =
          S.mapNatTrans (evaluationToColim j) ≫ 𝟙 (S.map colim)
        rw [Category.comp_id]
        ext
        · change S.X₁.map f ≫ colimit.ι S.X₁ k = colimit.ι S.X₁ j
          exact colimit.w S.X₁ f
        · change S.X₂.map f ≫ colimit.ι S.X₂ k = colimit.ι S.X₂ j
          exact colimit.w S.X₂ f
        · change S.X₃.map f ≫ colimit.ι S.X₃ k = colimit.ι S.X₃ j
          exact colimit.w S.X₃ f }

set_option backward.defeqAttrib.useBackward true in
private def shortComplexColimitCoconeIsColimit (S : ShortComplex (J ⥤ C)) :
    IsColimit (shortComplexColimitCocone S) :=
  ShortComplex.isColimitOfIsColimitπ _
    (colimit.isColimit S.X₁) (colimit.isColimit S.X₂) (colimit.isColimit S.X₃)

set_option backward.defeqAttrib.useBackward true in
private def pointwiseHomologyIso (S : ShortComplex (J ⥤ C)) :
    (E).functor.obj S ⋙ ShortComplex.homologyFunctor C ≅ S.homology :=
  NatIso.ofComponents (fun j ↦ S.mapHomologyIso ((evaluation J C).obj j))
    (fun f ↦ by
      change ShortComplex.homologyMap (S.mapNatTrans ((evaluation J C).map f)) ≫ _ =
        _ ≫ S.homology.map f
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rfl)

set_option backward.defeqAttrib.useBackward true in
private def shortComplexHomologyColimit (S : ShortComplex (J ⥤ C)) :
    IsColimit ((ShortComplex.homologyFunctor C).mapCocone (shortComplexColimitCocone S)) := by
  apply IsColimit.ofIsoColimit
    ((IsColimit.precomposeHomEquiv (pointwiseHomologyIso S) _).symm
      (colimit.isColimit S.homology))
  refine Cocone.ext (S.mapHomologyIso colim).symm (fun j ↦ ?_)
  change ((S.mapHomologyIso ((evaluation J C).obj j)).hom ≫
      colimit.ι S.homology j) ≫ (S.mapHomologyIso colim).inv =
    ShortComplex.homologyMap (S.mapNatTrans (evaluationToColim j))
  rw [Category.assoc, ShortComplex.homologyMap_mapNatTrans]
  rfl

/-- Homology in an abelian category preserves colimits of a shape with exact colimits. -/
theorem shortComplexHomology_preservesExactColimits (C J : Type*) [Category* C]
    [Category* J] [Abelian C] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) where
  preservesColimit {K} := by
    let S := (ShortComplex.functorEquivalence J C).inverse.obj K
    have : PreservesColimit
        (((ShortComplex.functorEquivalence J C).inverse ⋙
          (ShortComplex.functorEquivalence J C).functor).obj K)
        (ShortComplex.homologyFunctor C) :=
      preservesColimit_of_preserves_colimit_cocone (shortComplexColimitCoconeIsColimit S)
        (shortComplexHomologyColimit S)
    exact preservesColimit_of_iso_diagram _ ((ShortComplex.functorEquivalence J C).counitIso.app K)

#print axioms shortComplexHomology_preservesExactColimits

end

end LeanFormalizations.HomologicalAlgebra
