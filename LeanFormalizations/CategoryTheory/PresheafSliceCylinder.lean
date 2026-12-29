module

public import LeanFormalizations.CategoryTheory.PresheafRelativeCylinder
public import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Whiskering

/-!
# Exact cylinders in slices

The induced cylinder in Cisinski §2.5.1 sends a map to the base to its
composite with the original cylinder projection.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u v u' v' w w'

namespace LeanFormalizations.PresheafCylinder.RelativeCylinderData

variable {C : Type u} [Category.{v} C] [ModelCategory C]
variable (I : RelativeCylinderData C) (Y : C)

private def sliceFunctor : Over Y ⥤ Over Y where
  obj X := Over.mk (I.projection.app X.left ≫ X.hom)
  map {X Z} f := Over.homMk (I.cylinder.map f.left) (by
    change I.cylinder.map f.left ≫ I.projection.app Z.left ≫ Z.hom =
      I.projection.app X.left ≫ X.hom
    rw [← Category.assoc, I.projection.naturality, Functor.id_map,
      Category.assoc, Over.w])
  map_id X := by
    ext
    exact I.cylinder.map_id X.left
  map_comp f g := by
    ext
    exact I.cylinder.map_comp f.left g.left

private def sliceEndpoint
    (endpoint : 𝟭 C ⟶ I.cylinder)
    (h : ∀ X, endpoint.app X ≫ I.projection.app X = 𝟙 X) :
    𝟭 (Over Y) ⟶ sliceFunctor I Y where
  app X := Over.homMk (endpoint.app X.left) (by
    change endpoint.app X.left ≫ I.projection.app X.left ≫ X.hom = X.hom
    rw [← Category.assoc, h]
    exact Category.id_comp X.hom)
  naturality X Z f := by
    ext
    exact endpoint.naturality f.left

private def sliceProjection : sliceFunctor I Y ⟶ 𝟭 (Over Y) where
  app X := Over.homMk (I.projection.app X.left) rfl
  naturality X Z f := by
    ext
    exact I.projection.naturality f.left

private theorem sliceEndpoint_mono_boundary (X : Over Y) :
    Mono (coprod.desc
      ((sliceEndpoint I Y I.endpoint₀ I.endpoint₀_projection).app X)
      ((sliceEndpoint I Y I.endpoint₁ I.endpoint₁_projection).app X)) := by
  let F := Over.forget Y
  let j := coprod.desc
    ((sliceEndpoint I Y I.endpoint₀ I.endpoint₀_projection).app X)
    ((sliceEndpoint I Y I.endpoint₁ I.endpoint₁_projection).app X)
  let c := coprodComparison F X X
  have hc : c ≫ F.map j = coprod.desc (I.endpoint₀.app X.left) (I.endpoint₁.app X.left) := by
    apply coprod.hom_ext
    · simp only [c, inl_coprodComparison_assoc]
      have hg : coprod.inl ≫ j = (sliceEndpoint I Y I.endpoint₀ I.endpoint₀_projection).app X :=
        coprod.inl_desc _ _
      rw [← F.map_comp]
      exact (congrArg F.map hg).trans (coprod.inl_desc _ _).symm
    · simp only [c, inr_coprodComparison_assoc]
      have hg : coprod.inr ≫ j = (sliceEndpoint I Y I.endpoint₁ I.endpoint₁_projection).app X :=
        coprod.inr_desc _ _
      rw [← F.map_comp]
      exact (congrArg F.map hg).trans (coprod.inr_desc _ _).symm
  have : IsIso c := by dsimp [c]; infer_instance
  have : Mono (c ≫ F.map j) := hc ▸ I.mono_boundary X.left
  apply F.mono_of_mono_map
  exact (mono_comp_iff_of_isIso c (F.map j)).mp inferInstance

/-- The exact cylinder on the actual slice, with the weak-equivalence projection
in its induced model structure. Its object over `Y` has map `σ ≫ p`. -/
public def slice (Y : C) : RelativeCylinderData (Over Y) where
  cylinder := sliceFunctor I Y
  endpoint₀ := sliceEndpoint I Y I.endpoint₀ I.endpoint₀_projection
  endpoint₁ := sliceEndpoint I Y I.endpoint₁ I.endpoint₁_projection
  projection := sliceProjection I Y
  endpoint₀_projection X := by
    ext
    exact I.endpoint₀_projection X.left
  endpoint₁_projection X := by
    ext
    exact I.endpoint₁_projection X.left
  weakEquivalence_projection X := (weakEquivalences_over_iff _ _).mpr
    (I.weakEquivalence_projection X.left)
  mono_map f := by
    intro _
    let : Mono f.left := inferInstance
    apply (Over.forget Y).mono_of_mono_map
    change Mono (I.cylinder.map f.left)
    exact I.mono_map _
  mono_boundary := sliceEndpoint_mono_boundary I Y
  pullback₀ f := IsPullback.of_map_of_faithful (Over.forget Y) (I.pullback₀ f.left)
  pullback₁ f := IsPullback.of_map_of_faithful (Over.forget Y) (I.pullback₁ f.left)

/-- Forgetting the base commutes with the induced cylinder functor. -/
public theorem slice_forget : (I.slice Y).cylinder ⋙ Over.forget Y =
    Over.forget Y ⋙ I.cylinder := by
  rfl

/-- The induced cylinder has the structural map prescribed in §2.5.1. -/
public theorem slice_obj (X : Over Y) :
    (I.slice Y).cylinder.obj X = Over.mk (I.projection.app X.left ≫ X.hom) := by
  rfl

/-- Colimit preservation of the exact cylinder passes to the slice. -/
public theorem preservesColimitsOfSize_slice [PreservesColimitsOfSize.{w, w'} I.cylinder] :
    PreservesColimitsOfSize.{w, w'} (I.slice Y).cylinder := by
  have : PreservesColimitsOfSize.{w, w'} ((I.slice Y).cylinder ⋙ Over.forget Y) := by
    rw [I.slice_forget]
    infer_instance
  refine ⟨?_⟩
  intro J _
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (Over.forget Y)

section Equivalence

variable {D : Type u'} [Category.{v'} D] (e : C ≌ D)

private def transportedEndpoint (endpoint : 𝟭 C ⟶ I.cylinder) :
    𝟭 D ⟶ e.inverse ⋙ I.cylinder ⋙ e.functor :=
  e.counitIso.inv ≫ Functor.whiskerLeft e.inverse (Functor.whiskerRight endpoint e.functor)

private def transportedProjection : e.inverse ⋙ I.cylinder ⋙ e.functor ⟶ 𝟭 D :=
  Functor.whiskerLeft e.inverse (Functor.whiskerRight I.projection e.functor) ≫ e.counitIso.hom

private theorem transportedEndpoint_projection
    (endpoint : 𝟭 C ⟶ I.cylinder)
    (h : ∀ X, endpoint.app X ≫ I.projection.app X = 𝟙 X) (X : D) :
    (transportedEndpoint I e endpoint).app X ≫ (transportedProjection I e).app X = 𝟙 X := by
  change (e.counitIso.inv.app X ≫ e.functor.map (endpoint.app (e.inverse.obj X))) ≫
    e.functor.map (I.projection.app (e.inverse.obj X)) ≫ e.counitIso.hom.app X = 𝟙 X
  rw [Category.assoc, ← e.functor.map_comp_assoc, h, e.functor.map_id, Category.id_comp]
  exact e.counitIso.inv_hom_id_app X

private theorem transportedEndpoint_mono_boundary [HasFiniteCoproducts D] (X : D) :
    Mono (coprod.desc
      ((transportedEndpoint I e I.endpoint₀).app X)
      ((transportedEndpoint I e I.endpoint₁).app X)) := by
  let q := e.counitIso.inv.app X
  let a := e.inverse.obj X
  let comparison := coprod.map q q ≫ coprodComparison e.functor a a
  have h : comparison ≫ e.functor.map (coprod.desc (I.endpoint₀.app a) (I.endpoint₁.app a)) =
      coprod.desc ((transportedEndpoint I e I.endpoint₀).app X)
        ((transportedEndpoint I e I.endpoint₁).app X) := by
    apply coprod.hom_ext
    · simp only [comparison, Category.assoc, coprod.inl_map_assoc, coprod.inl_desc]
      change q ≫ (coprod.inl ≫ coprodComparison e.functor a a ≫
        e.functor.map (coprod.desc (I.endpoint₀.app a) (I.endpoint₁.app a))) =
        q ≫ e.functor.map (I.endpoint₀.app a)
      congr 1
      exact (inl_coprodComparison_assoc e.functor a a _).trans (by
        rw [← e.functor.map_comp, coprod.inl_desc])
    · simp only [comparison, Category.assoc, coprod.inr_map_assoc, coprod.inr_desc]
      change q ≫ (coprod.inr ≫ coprodComparison e.functor a a ≫
        e.functor.map (coprod.desc (I.endpoint₀.app a) (I.endpoint₁.app a))) =
        q ≫ e.functor.map (I.endpoint₁.app a)
      congr 1
      exact (inr_coprodComparison_assoc e.functor a a _).trans (by
        rw [← e.functor.map_comp, coprod.inr_desc])
  rw [← h]
  let : IsIso q := by
    dsimp only [q]
    infer_instance
  let : IsIso (coprod.map q q) :=
    inferInstanceAs (IsIso (coprod.mapIso (asIso q) (asIso q)).hom)
  let : IsIso comparison := by
    dsimp only [comparison]
    infer_instance
  have hm : Mono (e.functor.map (coprod.desc (I.endpoint₀.app a) (I.endpoint₁.app a))) :=
    @Functor.map_mono _ _ _ _ e.functor inferInstance _ _ _ (I.mono_boundary a)
  exact (mono_comp_iff_of_isIso comparison _).mpr hm

private theorem transportedEndpoint_pullback
    (endpoint : 𝟭 C ⟶ I.cylinder)
    (h : ∀ {X Z : C} (f : X ⟶ Z) [Mono f],
      IsPullback (endpoint.app X) f (I.cylinder.map f) (endpoint.app Z))
    {X Z : D} (f : X ⟶ Z) [Mono f] :
    IsPullback ((transportedEndpoint I e endpoint).app X) f
      ((e.inverse ⋙ I.cylinder ⋙ e.functor).map f) ((transportedEndpoint I e endpoint).app Z) := by
  have hp := (h (e.inverse.map f)).map e.functor
  refine hp.of_iso (e.counitIso.app X) (Iso.refl _) (e.counitIso.app Z) (Iso.refl _) ?_ ?_ ?_ ?_
  · change e.functor.map (endpoint.app (e.inverse.obj X)) ≫ 𝟙 _ =
      e.counitIso.hom.app X ≫ e.counitIso.inv.app X ≫ e.functor.map (endpoint.app (e.inverse.obj X))
    simp
  · exact e.counitIso.hom.naturality f
  · simp
  · change e.functor.map (endpoint.app (e.inverse.obj Z)) ≫ 𝟙 _ =
      e.counitIso.hom.app Z ≫ e.counitIso.inv.app Z ≫ e.functor.map (endpoint.app (e.inverse.obj Z))
    simp

/-- Transport an exact cylinder through an equivalence whose forward functor
preserves weak equivalences. -/
public def transport [ModelCategory D]
    (hW : ∀ {X Z : C} (f : X ⟶ Z), WeakEquivalence f → WeakEquivalence (e.functor.map f)) :
    RelativeCylinderData D where
  cylinder := e.inverse ⋙ I.cylinder ⋙ e.functor
  endpoint₀ := transportedEndpoint I e I.endpoint₀
  endpoint₁ := transportedEndpoint I e I.endpoint₁
  projection := transportedProjection I e
  endpoint₀_projection := transportedEndpoint_projection I e I.endpoint₀ I.endpoint₀_projection
  endpoint₁_projection := transportedEndpoint_projection I e I.endpoint₁ I.endpoint₁_projection
  weakEquivalence_projection X := by
    change WeakEquivalence
      (e.functor.map (I.projection.app (e.inverse.obj X)) ≫ e.counitIso.hom.app X)
    let : WeakEquivalence (e.functor.map (I.projection.app (e.inverse.obj X))) :=
      hW _ (I.weakEquivalence_projection (e.inverse.obj X))
    infer_instance
  mono_map f := by
    intro _
    let : Mono (I.cylinder.map (e.inverse.map f)) := I.mono_map _
    change Mono (e.functor.map (I.cylinder.map (e.inverse.map f)))
    infer_instance
  mono_boundary := transportedEndpoint_mono_boundary I e
  pullback₀ := transportedEndpoint_pullback I e I.endpoint₀ I.pullback₀
  pullback₁ := transportedEndpoint_pullback I e I.endpoint₁ I.pullback₁

/-- The transported cylinder preserves the same colimit sizes. -/
public theorem preservesColimitsOfSize_transport [ModelCategory D]
    [PreservesColimitsOfSize.{w, w'} I.cylinder]
    (hW : ∀ {X Z : C} (f : X ⟶ Z), WeakEquivalence f → WeakEquivalence (e.functor.map f)) :
    PreservesColimitsOfSize.{w, w'} (I.transport e hW).cylinder := by
  change PreservesColimitsOfSize.{w, w'} (e.inverse ⋙ I.cylinder ⋙ e.functor)
  infer_instance

end Equivalence

end LeanFormalizations.PresheafCylinder.RelativeCylinderData
