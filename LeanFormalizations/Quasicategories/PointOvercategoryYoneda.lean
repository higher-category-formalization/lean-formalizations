module

public import LeanFormalizations.Quasicategories.EdgeTransport
public import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
public import LeanFormalizations.Quasicategories.PointOvercategoryFinal

/-!
# Yoneda evaluation for right fibrations

A family of maps over the base from the actual point overcategory can be
evaluated at its identity. Right anodyneness of the identity inclusion
makes this evaluation a trivial Kan fibration into the strict vertex fiber.

See Cisinski, *Higher Categories and Homotopical Algebra*, Chapter 5, and
[HTT §4.1.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L45-L54).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The identity of a point in its overcategory projects to that point as a simplicial map. -/
theorem pointOvercategoryIdentity_comp_projection {C : SSet.{u}} (y : C _⦋0⦌) :
    (SSet.const (pointOvercategoryIdentity y) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) = SSet.const y := by
  rw [SSet.const_comp, leftJoinExtensionsProjection_app_identity]

/-- Evaluate a family of maps over the base from the actual point overcategory
at its identity, with values in the strict fiber over the point. -/
@[expose]
noncomputable def pointOvercategorySectionEvaluation {X C : SSet.{u}} (p : X ⟶ C) (y : C _⦋0⦌) :
    sectionSpace p (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) ⟶
      pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) :=
  pointSectionEvaluation p (leftJoinExtensionsProjection (SSet.const y))
      (SSet.const (pointOvercategoryIdentity y)) ≫
    eqToHom (congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p v)
      (pointOvercategoryIdentity_comp_projection y))

/-- Evaluation on the identity from the actual overcategory into the strict
vertex fiber of a right fibration has the all-monomorphisms lifting property. -/
theorem rlp_monomorphisms_pointOvercategorySectionEvaluation {X C : SSet.{u}} [C.Quasicategory]
    (p : X ⟶ C) (hp : rightFibrations p) (y : C _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pointOvercategorySectionEvaluation p y) := by
  have hr := rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne p hp
    (leftJoinExtensionsProjection (SSet.const y)) (SSet.const (pointOvercategoryIdentity y))
    (isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp).comp_mem _ _ hr
    (MorphismProperty.rlp_of_isIso _ (eqToHom (congrArg
      (fun v : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p v) (pointOvercategoryIdentity_comp_projection y))))

private theorem pullback_fst_after_point_cast {X Y : SSet.{u}} (p : X ⟶ Y)
    {v w : (Δ[0] : SSet.{u}) ⟶ Y} (e : v = w) :
    eqToHom (congrArg (fun i : (Δ[0] : SSet.{u}) ⟶ Y ↦ pullback p i) e) ≫
      pullback.fst p w = pullback.fst p v := by
  subst w
  simp

/-- The first projection of Yoneda evaluation is restriction of the actual
section family to the identity of the representable. -/
theorem pointOvercategorySectionEvaluation_fst_eq_family {X C K : SSet.{u}} (p : X ⟶ C)
    (y : C _⦋0⦌)
    (h : K ⟶ sectionSpace p (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))) :
    h ≫ pointOvercategorySectionEvaluation p y ≫
        pullback.fst p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        (SSet.const (pointOvercategoryIdentity y) : (Δ[0] : SSet.{u}) ⟶ _) ▷ K ≫
        (sectionSpaceHomEquiv p (leftJoinExtensionsProjection (SSet.const y)) K h).val := by
  let g := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let i : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const (pointOvercategoryIdentity y)
  have e : i ≫ g = SSet.const y := pointOvercategoryIdentity_comp_projection y
  have hcast := pullback_fst_after_point_cast p e
  have hfamily := pointSectionEvaluation_fst_eq_family p g i h
  simp only [pointOvercategorySectionEvaluation, Category.assoc]
  change h ≫ pointSectionEvaluation p g i ≫
      eqToHom (congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p v) e) ≫
        pullback.fst p (SSet.const y) = _
  rw [hcast]
  exact hfamily

end LeanFormalizations.Quasicategories
