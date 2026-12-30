module

public import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms
public import Mathlib.CategoryTheory.Limits.Presheaf
import LeanFormalizations.Quasicategories.FinalObjects
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem presheaf_mono_criterion {C : Type u} [SmallCategory C]
    {F : SSet.{u} ⥤ Cᵒᵖ ⥤ Type u} {U : (Cᵒᵖ ⥤ Type u) ⥤ SSet.{u}} (adj : F ⊣ U) :
    F.PreservesMonomorphisms ↔ Mono (F.map (SSet.boundary 1).ι) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ⟨?_⟩⟩
  intro X Y f hf
  apply (NatTrans.mono_iff_mono_app _).2
  intro c
  let eval := (evaluation Cᵒᵖ (Type u)).obj c
  let constant := (Functor.const SimplexCategoryᵒᵖ : Type u ⥤ SSet.{u})
  let G := (F ⋙ eval) ⋙ constant
  let adjG := (adj.comp (evaluationAdjunctionLeft (Type u) c)).comp
    (constLimAdj (J := SimplexCategoryᵒᵖ) (C := Type u))
  have hG : Mono (G.map (SSet.boundary 1).ι) := by
    apply (NatTrans.mono_iff_mono_app _).2
    intro d
    exact (NatTrans.mono_iff_mono_app _).1 h c
  let _ : G.PreservesMonomorphisms :=
    (preservesMonomorphisms_iff_mono_map_boundary_one (show G ⊣ _ from adjG)).2 hG
  let _ : Mono f := hf
  exact (NatTrans.mono_iff_mono_app (G.map f)).1 inferInstance (op ⦋0⦌)

private def boundaryOne_isColimit :
    IsColimit (BinaryCofan.mk (SSet.boundary.ι (0 : Fin 2))
      (SSet.boundary.ι (1 : Fin 2)) :
      BinaryCofan (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) := by
  refine BinaryCofan.IsColimit.mk _
    (fun f g ↦ boundaryOneOfVertices (SSet.yonedaEquiv g) (SSet.yonedaEquiv f)) ?_ ?_ ?_
  · intro T f g
    simpa using boundaryOneOfVertices_face g f (0 : Fin 2)
  · intro T f g
    simpa using boundaryOneOfVertices_face g f (1 : Fin 2)
  · intro T f g m hf hg
    apply SSet.boundary.hom_ext
    intro i
    rw [boundaryOneOfVertices_face g f i]
    fin_cases i
    · simpa using hf
    · simpa using hg

/-- Cisinski Proposition 3.1.13. The colimit extension of a cosimplicial
presheaf preserves monomorphisms exactly when the two cofaces of the
interval give a monomorphism from the coproduct of its endpoints. -/
theorem preservesMonomorphisms_presheafExtension_iff {C : Type u} [SmallCategory C]
    (A : SimplexCategory ⥤ Cᵒᵖ ⥤ Type u) :
    ((SSet.stdSimplex.{u}).leftKanExtension A).PreservesMonomorphisms ↔
      Mono (coprod.desc (A.map (SimplexCategory.δ (0 : Fin 2)))
        (A.map (SimplexCategory.δ (1 : Fin 2)))) := by
  let L := uliftYoneda.{u, 0, 0}.leftKanExtension A
  let α := uliftYoneda.{u, 0, 0}.leftKanExtensionUnit A
  let endpoints := coprod.desc (A.map (SimplexCategory.δ (0 : Fin 2)))
    (A.map (SimplexCategory.δ (1 : Fin 2)))
  change L.PreservesMonomorphisms ↔ Mono endpoints
  let adj := Presheaf.uliftYonedaAdjunction.{u, 0, u} L α
  rw [presheaf_mono_criterion adj]
  let _ : PreservesColimits L := adj.leftAdjoint_preservesColimits
  let _ : IsIso α := Presheaf.isIso_of_isLeftKanExtension.{u, 0, u} L α
  let atPoint : A.obj ⦋0⦌ ⟶ L.obj (Δ[0] : SSet.{u}) := α.app ⦋0⦌
  let atInterval : A.obj ⦋1⦌ ⟶ L.obj (Δ[1] : SSet.{u}) := α.app ⦋1⦌
  let _ : IsIso atPoint := inferInstanceAs (IsIso (α.app ⦋0⦌))
  let _ : IsIso atInterval := inferInstanceAs (IsIso (α.app ⦋1⦌))
  let intervalBoundary := L.map (SSet.boundary 1).ι
  let mappedBoundary := mapIsColimitOfPreservesOfIsColimit L _ _ boundaryOne_isColimit
  let chosen := coprodIsCoprod (L.obj (Δ[0] : SSet.{u})) (L.obj (Δ[0] : SSet.{u}))
  let comparison : L.obj (Δ[0] : SSet.{u}) ⨿ L.obj (Δ[0] : SSet.{u}) ≅
      L.obj (∂Δ[1] : SSet.{u}) := chosen.coconePointUniqueUpToIso mappedBoundary
  let e := coprod.mapIso (asIso (atPoint)) (asIso (atPoint)) ≪≫ comparison
  have left : coprod.inl ≫ comparison.hom ≫ intervalBoundary =
      L.map (SSet.stdSimplex.δ (0 : Fin 2)) := by
    have leg : coprod.inl ≫ comparison.hom = L.map (SSet.boundary.ι (0 : Fin 2)) :=
      chosen.comp_coconePointUniqueUpToIso_hom mappedBoundary ⟨WalkingPair.left⟩
    rw [← Category.assoc, leg, ← L.map_comp, SSet.boundary.ι_ι]
  have right : coprod.inr ≫ comparison.hom ≫ intervalBoundary =
      L.map (SSet.stdSimplex.δ (1 : Fin 2)) := by
    have leg : coprod.inr ≫ comparison.hom = L.map (SSet.boundary.ι (1 : Fin 2)) :=
      chosen.comp_coconePointUniqueUpToIso_hom mappedBoundary ⟨WalkingPair.right⟩
    rw [← Category.assoc, leg, ← L.map_comp, SSet.boundary.ι_ι]
  have compare : e.hom ≫ intervalBoundary = endpoints ≫ atInterval := by
    change (coprod.map (atPoint) (atPoint) ≫ comparison.hom) ≫ intervalBoundary = _
    apply coprod.hom_ext
    · rw [Category.assoc (coprod.map _ _) comparison.hom, coprod.inl_map_assoc, left]
      simp only [endpoints, coprod.inl_desc_assoc]
      exact (α.naturality (SimplexCategory.δ (0 : Fin 2))).symm
    · rw [Category.assoc (coprod.map _ _) comparison.hom, coprod.inr_map_assoc, right]
      simp only [endpoints, coprod.inr_desc_assoc]
      exact (α.naturality (SimplexCategory.δ (1 : Fin 2))).symm
  change Mono intervalBoundary ↔ Mono endpoints
  rw [← mono_comp_iff_of_isIso e.hom intervalBoundary, compare]
  constructor
  · intro h
    let _ : Mono (endpoints ≫ atInterval) := h
    exact mono_of_mono endpoints (atInterval)
  · intro h
    let _ : Mono endpoints := h
    exact mono_comp endpoints (atInterval)

end

end LeanFormalizations.Quasicategories
