module

public import LeanFormalizations.Quasicategories.EdgeTransport
public import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
public import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
# Yoneda evaluation for left fibrations

A family of maps over the base from the actual point undercategory can be
evaluated at its identity. Left anodyneness of the identity inclusion
makes this evaluation a trivial Kan fibration into the strict vertex fiber.

See Cisinski, *Higher Categories and Homotopical Algebra*, Chapter 5, and
[the dual restriction in HTT §4.1.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L45-L54).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The identity of a point in its undercategory projects to that point as a simplicial map. -/
theorem pointUndercategoryIdentity_comp_projection {C : SSet.{u}} (y : C _⦋0⦌) :
    (SSet.const (pointUndercategoryIdentity y) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) = SSet.const y := by
  rw [SSet.const_comp, joinExtensionsProjection_app_identity]

/-- Evaluate a family of maps over the base from the actual point undercategory
at its identity, with values in the strict fiber over the point. -/
@[expose]
noncomputable def pointUndercategorySectionEvaluation {X C : SSet.{u}} (p : X ⟶ C) (y : C _⦋0⦌) :
    sectionSpace p (joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) ⟶
      pullback p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) :=
  pointSectionEvaluation p (joinExtensionsProjection (SSet.const y))
      (SSet.const (pointUndercategoryIdentity y)) ≫
    eqToHom (congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p v)
      (pointUndercategoryIdentity_comp_projection y))

/-- Evaluation on the identity from the actual undercategory into the strict
vertex fiber of a left fibration has the all-monomorphisms lifting property. -/
theorem rlp_monomorphisms_pointUndercategorySectionEvaluation {X C : SSet.{u}} [C.Quasicategory]
    (p : X ⟶ C) (hp : leftFibrations p) (y : C _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pointUndercategorySectionEvaluation p y) := by
  have hr := rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp
    (joinExtensionsProjection (SSet.const y)) (SSet.const (pointUndercategoryIdentity y))
    (isInitial_pointUndercategoryIdentity y).leftAnodyneExtensions_point
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp).comp_mem _ _ hr
    (MorphismProperty.rlp_of_isIso _ (eqToHom (congrArg
      (fun v : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p v) (pointUndercategoryIdentity_comp_projection y))))

/-- The first projection of Yoneda evaluation is restriction of the actual
section family to the identity of the representable. -/
theorem pointUndercategorySectionEvaluation_fst_eq_family {X C K : SSet.{u}} (p : X ⟶ C)
    (y : C _⦋0⦌)
    (h : K ⟶ sectionSpace p (joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))) :
    h ≫ pointUndercategorySectionEvaluation p y ≫
        pullback.fst p (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        (SSet.const (pointUndercategoryIdentity y) : (Δ[0] : SSet.{u}) ⟶ _) ▷ K ≫
        (sectionSpaceHomEquiv p (joinExtensionsProjection (SSet.const y)) K h).val := by
  let g := joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let i : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const (pointUndercategoryIdentity y)
  have e : i ≫ g = SSet.const y := pointUndercategoryIdentity_comp_projection y
  have hcast := pullback_fst_after_point_cast p e
  have hfamily := pointSectionEvaluation_fst_eq_family p g i h
  simp only [pointUndercategorySectionEvaluation, Category.assoc]
  change h ≫ pointSectionEvaluation p g i ≫
      eqToHom (congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p v) e) ≫
        pullback.fst p (SSet.const y) = _
  rw [hcast]
  exact hfamily

end LeanFormalizations.Quasicategories
