module

public import LeanFormalizations.Quasicategories.RepresentableColimitCocones
public import LeanFormalizations.Quasicategories.OppositeCoconeFibers

import LeanFormalizations.Quasicategories.ConeFibersPushouts

/-!
# Left and right mapping simplicial sets under opposite

A left mapping simplicial set from `x` to `y` is the strict fiber at `y`
of the undercategory projection at `x`. The opposite is the right
mapping simplicial set from the opposite of `y` to the opposite of `x`.
The isomorphism keeps the actual slice and point projections. See
Lurie, *Higher Topos Theory*, §1.2.2 and Proposition 1.2.9.2.
-/

public section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {X : SSet.{u}}

private theorem opPoint_diagram_eq (x : X _⦋0⦌) :
    (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      SSet.const (SSet.opObjEquiv.symm x) := by
  rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]

/-- Opposite duality of the actual undercategory at a point. -/
def oppositePointUndercategoryIso (x : X _⦋0⦌) :
    (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).op ≅
      leftJoinExtensions (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op) := by
  let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let k := (SSet.stdSimplex.opIso ⦋0⦌).inv
  have : IsIso (leftJoinExtensionsRestrict k (SSet.opFunctor.map p)) :=
    isIso_leftJoinExtensionsRestrict k _
  exact joinExtensionsOpIso p ≪≫ asIso (leftJoinExtensionsRestrict k (SSet.opFunctor.map p)) ≪≫
    eqToIso (congrArg leftJoinExtensions (opPoint_diagram_eq x))

/-- On joined maps the opposite point slice comparison reverses both
join factors and reindexes the fixed point by the standard point isomorphism. -/
theorem oppositePointUndercategoryIso_app_right (x : X _⦋0⦌)
    (d : SimplexCategoryᵒᵖ)
    (s : (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).op.obj d) :
    ((oppositePointUndercategoryIso x).hom.app d s).right =
      simplicialJoinBifunctor.map
        (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
      (oppositeUnderJoinSimplexIso Δ[0] d.unop).inv ≫
      SSet.opFunctor.map (SSet.opObjEquiv s).right := by
  let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let k := (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv
  have hIso : (oppositePointUndercategoryIso x).hom =
      (joinExtensionsOpIso p).hom ≫ leftJoinExtensionsRestrictTo k (opPoint_diagram_eq x) := by
    unfold oppositePointUndercategoryIso leftJoinExtensionsRestrictTo
    simp only [Iso.trans_hom, asIso_hom, eqToIso.hom]
    rfl
  rw [hIso]
  change ((leftJoinExtensionsRestrictTo k (opPoint_diagram_eq x)).app d
    ((joinExtensionsOpIso p).hom.app d s)).right = _
  simp only [leftJoinExtensionsRestrictTo_app_right, joinExtensionsOpIso_hom_app_right, k]
  rfl

/-- The point slice isomorphism intertwines the two actual projections. -/
theorem oppositePointUndercategoryIso_projection (x : X _⦋0⦌) :
    (oppositePointUndercategoryIso x).hom ≫
        leftJoinExtensionsProjection (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op) =
      SSet.opFunctor.map (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) := by
  unfold oppositePointUndercategoryIso
  simp only [Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc]
  rw [leftJoinExtensions_transport_projection (opPoint_diagram_eq x),
    leftJoinExtensionsRestrict_projection, joinExtensionsOpIso_projection]

/-- The opposite of the left mapping simplicial set is the right mapping simplicial set
with opposite endpoints in reversed order. -/
def leftMappingSpaceOpIso (x y : X _⦋0⦌) :
    (leftMappingSpace x y).op ≅ rightMappingSpace (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) := by
  unfold leftMappingSpace rightMappingSpace
  exact (isPullback_oppositeVertexFiber (joinExtensionsProjection (SSet.const x)) y
    (leftJoinExtensionsProjection (SSet.const (SSet.opObjEquiv.symm x)))
    (oppositePointUndercategoryIso x) (oppositePointUndercategoryIso_projection x)).isoPullback

/-- The first mapping-space projection is the opposite slice projection. -/
theorem leftMappingSpaceOpIso_hom_fst (x y : X _⦋0⦌) :
    (leftMappingSpaceOpIso x y).hom ≫
      pullback.fst (leftJoinExtensionsProjection
        (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op))
        (SSet.const (SSet.opObjEquiv.symm y)) =
      SSet.opFunctor.map (pullback.fst (joinExtensionsProjection (SSet.const x)) (SSet.const y)) ≫
        (oppositePointUndercategoryIso x).hom := by
  unfold leftMappingSpaceOpIso
  exact IsPullback.isoPullback_hom_fst _

/-- The second mapping-space projection is the opposite point projection. -/
theorem leftMappingSpaceOpIso_hom_snd (x y : X _⦋0⦌) :
    (leftMappingSpaceOpIso x y).hom ≫
      pullback.snd (leftJoinExtensionsProjection
        (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op))
        (SSet.const (SSet.opObjEquiv.symm y)) =
      SSet.opFunctor.map (pullback.snd (joinExtensionsProjection (SSet.const x)) (SSet.const y)) ≫
        (SSet.stdSimplex.opIso ⦋0⦌).hom := by
  unfold leftMappingSpaceOpIso
  exact IsPullback.isoPullback_hom_snd _

end

end LeanFormalizations.Quasicategories
