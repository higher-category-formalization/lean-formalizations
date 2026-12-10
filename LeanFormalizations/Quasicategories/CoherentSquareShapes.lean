module

public import LeanFormalizations.Quasicategories.SimplicialJoinDiagonals
public import LeanFormalizations.Quasicategories.SimplicialJoinPushouts
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The two coherent square shapes

The left cone on a cospan and the right cone on a span are both obtained by
gluing two standard triangles along the same diagonal. The comparison preserves
the triangle through the upper-right corner and the triangle through the
lower-left corner. See Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Lemma 1.7.13, Convention 1.7.15 and Definition 1.7.16.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private noncomputable abbrev joinPointLeft :=
  simplicialJoinUnderLeft (Δ[0] : SSet.{u}) ⋙ Under.forget Δ[0]

private noncomputable abbrev joinPointRight :=
  simplicialJoinUnderRight (Δ[0] : SSet.{u}) ⋙ Under.forget Δ[0]

/-- The triangle obtained by joining the cospan leg with the left cone point. -/
noncomputable def cospanConeTriangle (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    Δ[2] ⟶ simplicialJoin Δ[0] (Λ[2, 2] : SSet.{u}) :=
  (simplicialJoinStdIso 0 1).inv ≫
    (simplicialJoinUnderLeft (Δ[0] : SSet.{u}) ⋙ Under.forget Δ[0]).map leg

/-- The triangle obtained by joining the span leg with the right cone point. -/
noncomputable def spanCoconeTriangle (leg : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) :
    Δ[2] ⟶ simplicialJoin (Λ[2, 0] : SSet.{u}) Δ[0] :=
  (simplicialJoinStdIso 1 0).inv ≫
    (simplicialJoinUnderRight (Δ[0] : SSet.{u}) ⋙ Under.forget Δ[0]).map leg

/-- The cospan cone glues its two triangles along the standard diagonal. -/
theorem isPushout_cospanCone :
    IsPushout (SSet.stdSimplex.{u}.δ (1 : Fin 3)) (SSet.stdSimplex.δ (1 : Fin 3))
      (cospanConeTriangle SSet.horn₂₂.ι₀₂) (cospanConeTriangle SSet.horn₂₂.ι₁₂) := by
  let _ : PreservesColimitsOfShape WalkingSpan joinPointLeft.{u} :=
    simplicialJoinLeft_preservesPushouts Δ[0]
  have h := joinPointLeft.{u}.map_isPushout SSet.horn₂₂.isPushout
  exact h.of_iso (simplicialJoinStdIso 0 0) (simplicialJoinStdIso 0 1)
    (simplicialJoinStdIso 0 1) (Iso.refl _)
    simplicialJoinPoint_target_diagonal simplicialJoinPoint_target_diagonal
    ((Category.comp_id _).trans ((simplicialJoinStdIso 0 1).hom_inv_id_assoc _).symm)
    ((Category.comp_id _).trans ((simplicialJoinStdIso 0 1).hom_inv_id_assoc _).symm)

/-- The span cocone glues its two triangles along the standard diagonal. -/
theorem isPushout_spanCocone :
    IsPushout (SSet.stdSimplex.{u}.δ (1 : Fin 3)) (SSet.stdSimplex.δ (1 : Fin 3))
      (spanCoconeTriangle SSet.horn₂₀.ι₀₁) (spanCoconeTriangle SSet.horn₂₀.ι₀₂) := by
  let _ : PreservesColimitsOfShape WalkingSpan joinPointRight.{u} :=
    simplicialJoinRight_preservesPushouts Δ[0]
  have h := joinPointRight.{u}.map_isPushout SSet.horn₂₀.isPushout
  exact h.of_iso (simplicialJoinStdIso 0 0) (simplicialJoinStdIso 1 0)
    (simplicialJoinStdIso 1 0) (Iso.refl _)
    simplicialJoinSource_point_diagonal simplicialJoinSource_point_diagonal
    ((Category.comp_id _).trans ((simplicialJoinStdIso 1 0).hom_inv_id_assoc _).symm)
    ((Category.comp_id _).trans ((simplicialJoinStdIso 1 0).hom_inv_id_assoc _).symm)

/-- The fiber and cofiber square shapes are isomorphic, as pushouts of the shared diagonal. -/
noncomputable def fiberCofiberSquareShapeIso :
    simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ≅ simplicialJoin (Λ[2, 0] : SSet.{u}) Δ[0] :=
  isPushout_cospanCone.isoIsPushout _ _ isPushout_spanCocone

/-- The shape isomorphism preserves the triangle through the upper-right corner. -/
theorem fiberCofiberSquareShapeIso_first_triangle :
    cospanConeTriangle SSet.horn₂₂.ι₀₂ ≫ fiberCofiberSquareShapeIso.{u}.hom =
      spanCoconeTriangle SSet.horn₂₀.ι₀₁ :=
  isPushout_cospanCone.inl_isoIsPushout_hom _ _ isPushout_spanCocone

/-- The shape isomorphism preserves the triangle through the lower-left corner. -/
theorem fiberCofiberSquareShapeIso_second_triangle :
    cospanConeTriangle SSet.horn₂₂.ι₁₂ ≫ fiberCofiberSquareShapeIso.{u}.hom =
      spanCoconeTriangle SSet.horn₂₀.ι₀₂ :=
  isPushout_cospanCone.inr_isoIsPushout_hom _ _ isPushout_spanCocone

end LeanFormalizations.Quasicategories
