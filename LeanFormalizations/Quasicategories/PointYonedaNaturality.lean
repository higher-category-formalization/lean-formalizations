module

public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import LeanFormalizations.Quasicategories.PointOvercategoryYoneda
public import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

/-!
# Naturality of point-slice Yoneda evaluation

Postcomposition over the common base commutes with evaluation at the
identity in both point slices. The vertex-fiber map is the actual
pullback comparison, and changing the label of the equal point respects
this comparison.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Evaluation at the identity of a point overcategory is natural for
maps of total spaces over the same base. -/
theorem sectionSpacePostcompose_pointOvercategorySectionEvaluation {X X' C : SSet.{u}}
    (p : X ⟶ C) (q : X' ⟶ C) (f : X ⟶ X') (hf : f ≫ q = p) (y : C _⦋0⦌) :
    sectionSpacePostcompose p q f hf
        (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) ≫
      pointOvercategorySectionEvaluation q y =
    pointOvercategorySectionEvaluation p y ≫ vertexFiberMap p q f hf (SSet.const y) := by
  let g := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let i : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const (pointOvercategoryIdentity y)
  have e : i ≫ g = SSet.const y := pointOvercategoryIdentity_comp_projection y
  let transport := fun {A : SSet.{u}} (r : A ⟶ C) ↦ eqToHom (congrArg (fun v : Δ[0] ⟶ C ↦ pullback r v) e)
  change sectionSpacePostcompose p q f hf g ≫ (pointSectionEvaluation q g i ≫ transport q) =
    (pointSectionEvaluation p g i ≫ transport p) ≫ vertexFiberMap p q f hf (SSet.const y)
  rw [← Category.assoc, sectionSpacePostcompose_pointSectionEvaluation, Category.assoc]
  have h : vertexFiberMap p q f hf (i ≫ g) ≫ transport q =
      transport p ≫ vertexFiberMap p q f hf (SSet.const y) :=
    vertexFiberMap_rebase p q f hf e
  rw [h, Category.assoc]

/-- Evaluation at the identity of a point undercategory is natural for
maps of total spaces over the same base. -/
theorem sectionSpacePostcompose_pointUndercategorySectionEvaluation {X X' C : SSet.{u}}
    (p : X ⟶ C) (q : X' ⟶ C) (f : X ⟶ X') (hf : f ≫ q = p) (y : C _⦋0⦌) :
    sectionSpacePostcompose p q f hf
        (joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) ≫
      pointUndercategorySectionEvaluation q y =
    pointUndercategorySectionEvaluation p y ≫ vertexFiberMap p q f hf (SSet.const y) := by
  let g := joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let i : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const (pointUndercategoryIdentity y)
  have e : i ≫ g = SSet.const y := pointUndercategoryIdentity_comp_projection y
  let transport := fun {A : SSet.{u}} (r : A ⟶ C) ↦ eqToHom (congrArg (fun v : Δ[0] ⟶ C ↦ pullback r v) e)
  change sectionSpacePostcompose p q f hf g ≫ (pointSectionEvaluation q g i ≫ transport q) =
    (pointSectionEvaluation p g i ≫ transport p) ≫ vertexFiberMap p q f hf (SSet.const y)
  rw [← Category.assoc, sectionSpacePostcompose_pointSectionEvaluation, Category.assoc]
  have h : vertexFiberMap p q f hf (i ≫ g) ≫ transport q =
      transport p ≫ vertexFiberMap p q f hf (SSet.const y) :=
    vertexFiberMap_rebase p q f hf e
  rw [h, Category.assoc]

end LeanFormalizations.Quasicategories
