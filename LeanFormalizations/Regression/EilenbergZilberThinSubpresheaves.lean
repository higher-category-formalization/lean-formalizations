import LeanFormalizations

open CategoryTheory Opposite HomotopicalAlgebra LeanFormalizations SimplexCategory
open LeanFormalizations.PresheafCylinder
open scoped Simplicial

namespace LeanFormalizations.Regression.EilenbergZilberThinSubpresheaves

private abbrev edge := uliftYoneda.{0}.obj ⦋1⦌

private def vertexSubpresheaf : Subfunctor edge :=
  Subfunctor.range (uliftYoneda.{0}.map (δ (n := 0) 0))

private def constantEdge : vertexSubpresheaf.toFunctor.obj (op ⦋1⦌) :=
  ⟨ULift.up (σ (n := 0) 0 ≫ δ 0), ⟨ULift.up (σ 0), rfl⟩⟩

-- The restriction along the nonidentity σ₀ is internally degenerate in
-- the actual subpresheaf given by the image of one vertex of Δ[1].
example (E : EilenbergZilber SimplexCategory) (hdegree : ∀ a, E.degree a = a.len) :
    ¬ E.Nondegenerate vertexSubpresheaf.toFunctor constantEdge := by
  intro h
  have hx : E.Nondegenerate edge constantEdge.1 :=
    (E.nondegenerate_subfunctor_iff vertexSubpresheaf constantEdge).1 h
  exact hx (σ 0) (ULift.up (δ 0)) (by rw [hdegree, hdegree]; decide) rfl

-- The same edge's actual boundary map factors through the vertex image.
example (E : EilenbergZilber SimplexCategory) :
    ∃ q : (E.boundary ⦋1⦌).uliftFunctor.{0} ⟶ vertexSubpresheaf.toFunctor,
      q ≫ vertexSubpresheaf.ι =
        (E.boundary ⦋1⦌).uliftFunctorInclusion ≫ uliftYonedaEquiv.symm constantEdge.1 := by
  apply (E.sectionBoundaryIn_iff_factors vertexSubpresheaf constantEdge.1).1
  intro b f _
  exact vertexSubpresheaf.map f.op constantEdge.2

-- In the fibrant case the theorem supplies the thin subpresheaf and relates
-- the original edge to an actual section whenever its boundary factors.
example [ModelCategory (SimplexCategoryᵒᵖ ⥤ Type)] [IsFibrant edge]
    (E : EilenbergZilber SimplexCategory) (I : RelativeCylinderData (SimplexCategoryᵒᵖ ⥤ Type))
    (mono_cof : ∀ {F G : SimplexCategoryᵒᵖ ⥤ Type} {f : F ⟶ G}, Mono f → Cofibration f) :
    ∃ S : Subfunctor edge, Maximal (E.IsThin I) S ∧
      ∀ q : (E.boundary ⦋1⦌).uliftFunctor.{0} ⟶ S.toFunctor,
        q ≫ S.ι = (E.boundary ⦋1⦌).uliftFunctorInclusion ≫ uliftYonedaEquiv.symm constantEdge.1 →
        ∃ x : S.toFunctor.obj (op ⦋1⦌), E.SectionBoundaryHomotopic I constantEdge.1 x.1 := by
  obtain ⟨S, hS, h⟩ := E.exists_maximalThin_with_boundaryRepresentatives I mono_cof (F := edge)
  exact ⟨S, hS, h _ constantEdge.1⟩

end LeanFormalizations.Regression.EilenbergZilberThinSubpresheaves
