module

public import LeanFormalizations.Quasicategories.RepresentableColimitCocones
public import LeanFormalizations.Quasicategories.OppositeCoconeFibers

/-!
# Left and right mapping simplicial sets under opposite

A left mapping simplicial set from `x` to `y` is the strict fiber at `y`
of the undercategory projection at `x`. The opposite is the right
mapping simplicial set from the opposite of `y` to the opposite of `x`.
The isomorphism keeps the actual slice and point projections. See
Lurie, *Higher Topos Theory*, §1.2.2 and Proposition 1.2.9.2.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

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
