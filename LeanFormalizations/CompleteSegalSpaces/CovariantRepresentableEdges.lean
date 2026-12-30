module

public import LeanFormalizations.CompleteSegalSpaces.InitialVertexPullback
public import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation

import LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

/-!
# The strict source family of a covariant representable

In horizontal degree zero the join representable is the source fiber of the
actual horizontal edge object. Its projection is the target face. This
identifies the ordered endpoints of edge families over a varying vertical
parameter.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial
open LeanFormalizations.Quasicategories

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private def restrictionIso (X : BisimplicialSet.{u}) {K L : SSet.{u}} (e : K ≅ L) :
    horizontalWeightedLimit X K ≅ horizontalWeightedLimit X L where
  hom := horizontalRestriction X e.inv
  inv := horizontalRestriction X e.hom
  hom_inv_id := by
    ext d f
    exact e.hom_inv_id_assoc (f : K ⟶ horizontalColumn X d)
  inv_hom_id := by
    ext d f
    exact e.inv_hom_id_assoc (f : L ⟶ horizontalColumn X d)

private noncomputable def edgeWeightIso (X : BisimplicialSet.{u}) :
    horizontalWeightedLimit X (simplicialJoin Δ[0] Δ[0]) ≅ X.obj (op ⦋1⦌) :=
  restrictionIso X (prefixPointJoinStdIso 0) ≪≫ horizontalWeightedLimitStdSimplex X 1

private theorem restrictEdge (X : BisimplicialSet.{u})
    (i : (Δ[0] : SSet.{u}) ⟶ simplicialJoin Δ[0] Δ[0])
    (v : ⦋0⦌ ⟶ ⦋1⦌) (h : i ≫ (prefixPointJoinStdIso 0).hom = SSet.stdSimplex.map v) :
    horizontalRestriction X i ≫ (horizontalWeightedLimitStdSimplex X 0).hom =
      (edgeWeightIso X).hom ≫ X.map v.op := by
  have hi : i = SSet.stdSimplex.map v ≫ (prefixPointJoinStdIso 0).inv := by
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hi, horizontalRestriction_comp, Category.assoc, horizontalRestriction_stdSimplex_map]
  rfl

private theorem vertexWeightedPoint_stdSimplex (X : BisimplicialSet.{u}) (a : Vertex X) :
    vertexWeightedPoint X a ≫ (horizontalWeightedLimitStdSimplex X 0).hom = SSet.const a := by
  ext d s
  exact SSet.yonedaEquiv_const _

/-- Read the joined simplex of a representable vertex as a horizontal edge. -/
noncomputable def covariantRepresentableEdgeMap (X : BisimplicialSet.{u}) (a : Vertex X) :
    (covariantRepresentable X a).obj (op ⦋0⦌) ⟶ X.obj (op ⦋1⦌) :=
  (horizontalWeightedLimitStdSimplex (covariantRepresentable X a) 0).inv ≫
    covariantRepresentableJoinMap X a Δ[0] ≫
    horizontalRestriction X (prefixPointJoinStdIso 0).inv ≫ (horizontalWeightedLimitStdSimplex X 1).hom

/-- The degree-zero representable is the strict source fiber of the horizontal edges. -/
theorem isPullback_covariantRepresentableEdgeMap (X : BisimplicialSet.{u}) (a : Vertex X) :
    IsPullback (covariantRepresentableEdgeMap X a) (SSet.stdSimplex.isTerminalObj₀.from _)
      (X.map (SimplexCategory.δ (1 : Fin 2)).op) (SSet.const a) := by
  refine (isPullback_covariantRepresentableJoinMap X a Δ[0]).of_iso
    (horizontalWeightedLimitStdSimplex (covariantRepresentable X a) 0)
    (edgeWeightIso X) (Iso.refl _) (horizontalWeightedLimitStdSimplex X 0) ?_ ?_ ?_ ?_
  · change _ = _ ≫ (horizontalWeightedLimitStdSimplex (covariantRepresentable X a) 0).inv ≫
      covariantRepresentableJoinMap X a Δ[0] ≫ (edgeWeightIso X).hom
    simp
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply restrictEdge
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
      ext i
      fin_cases i
      decide
    rw [prefixPointJoinStdIso_point, h]
  · simpa using vertexWeightedPoint_stdSimplex X a

/-- The horizontal source of the joined edge is the constant point at the selected vertex. -/
@[reassoc]
theorem covariantRepresentableEdgeMap_source (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentableEdgeMap X a ≫ X.map (SimplexCategory.δ (1 : Fin 2)).op =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const a :=
  (isPullback_covariantRepresentableEdgeMap X a).w

/-- The horizontal target is the actual projection out of the representable. -/
@[reassoc]
theorem covariantRepresentableEdgeMap_target (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentableEdgeMap X a ≫ X.map (SimplexCategory.δ (0 : Fin 2)).op =
      (covariantRepresentableProjection X a).app (op ⦋0⦌) := by
  have h := restrictEdge X (simplicialJoinInr Δ[0] Δ[0]) (SimplexCategory.δ (0 : Fin 2))
    (prefixPointJoinStdIso_base 0)
  change (_ ≫ _ ≫ (edgeWeightIso X).hom) ≫ _ = _
  simp only [Category.assoc, ← h]
  rw [← Category.assoc (covariantRepresentableJoinMap X a Δ[0]),
    covariantRepresentableJoinMap_projection, horizontalWeightedLimitStdSimplex_natural,
    Iso.inv_hom_id_assoc]

/-- A family in the degree-zero representable over `z` is an edge family from the chosen
source to `z`. The forward map is postcomposition with the comparison into the edge object. -/
noncomputable def covariantRepresentableEdgeFamilyEquiv (X : BisimplicialSet.{u}) (a : Vertex X)
    {K : SSet.{u}} (z : K ⟶ X.obj (op ⦋0⦌)) :
    {s : K ⟶ (covariantRepresentable X a).obj (op ⦋0⦌) //
      s ≫ (covariantRepresentableProjection X a).app (op ⦋0⦌) = z} ≃
    {f : K ⟶ X.obj (op ⦋1⦌) //
      f ≫ X.map (SimplexCategory.δ (1 : Fin 2)).op =
        SSet.stdSimplex.isTerminalObj₀.from K ≫ SSet.const a ∧
      f ≫ X.map (SimplexCategory.δ (0 : Fin 2)).op = z} := by
  let terminal := SSet.stdSimplex.isTerminalObj₀.{u}
  let h := isPullback_covariantRepresentableEdgeMap X a
  refine
    { toFun := fun s => ⟨s.val ≫ covariantRepresentableEdgeMap X a, ?_⟩
      invFun := fun f => ⟨h.lift f.val (terminal.from K) f.property.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · rw [Category.assoc, covariantRepresentableEdgeMap_source, ← Category.assoc]
      exact congrArg (· ≫ SSet.const a) (terminal.hom_ext _ _)
    · rw [Category.assoc, covariantRepresentableEdgeMap_target, s.property]
  · rw [← covariantRepresentableEdgeMap_target, ← Category.assoc, h.lift_fst]
    exact f.property.2
  · intro s
    apply Subtype.ext
    apply h.hom_ext
    · exact h.lift_fst _ _ _
    · exact terminal.hom_ext _ _
  · intro f
    exact Subtype.ext (h.lift_fst _ _ _)

/-- The comparison carries the specified identity point to the horizontal degeneracy. -/
theorem covariantRepresentableEdgeMap_identity (X : BisimplicialSet.{u}) (a : Vertex X) :
    verticalPoint (covariantRepresentableIdentityMap X a) ≫ covariantRepresentableEdgeMap X a =
      SSet.const a ≫ X.map (SimplexCategory.σ (0 : Fin 1)).op := by
  apply SSet.yonedaEquiv.injective
  let t := SSet.yonedaEquiv verticalPointIso.{u}.hom
  have h := vertexMapEquiv_eq_app (covariantRepresentable X a) (covariantRepresentableIdentityMap X a) t
  have ha : SSet.yonedaEquiv (verticalPoint (covariantRepresentableIdentityMap X a)) =
      covariantRepresentableIdentity X a := by
    rw [verticalPoint, SSet.yonedaEquiv_comp, ← h, covariantRepresentableIdentityMap, Equiv.apply_symm_apply]
  rw [SSet.yonedaEquiv_comp, ha, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  let b := vertexInColumn X a (op ⦋0⦌)
  let e := ((simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv Δ[0]
    (YonedaArrowComparison.pointed b)).trans SSet.yonedaEquiv
  have he : e (YonedaArrowComparison.joinConst b) = pointUndercategoryIdentity b :=
    (congrArg SSet.yonedaEquiv (YonedaArrowComparison.joinConst_identity b)).trans (SSet.yonedaEquiv_const _)
  have hj : e.symm (pointUndercategoryIdentity b) = YonedaArrowComparison.joinConst b :=
    (congrArg e.symm he).symm.trans (e.symm_apply_apply _)
  change SSet.yonedaEquiv ((prefixPointJoinStdIso 0).inv ≫
      (e.symm (pointUndercategoryIdentity b)).right) =
    (horizontalColumn X (op ⦋0⦌)).map (SimplexCategory.σ (0 : Fin 1)).op a
  rw [hj]
  change SSet.yonedaEquiv ((prefixPointJoinStdIso 0).inv ≫ SSet.const b) =
    (horizontalColumn X (op ⦋0⦌)).map (SimplexCategory.σ (0 : Fin 1)).op a
  rw [SSet.comp_const, show b = a from vertexInColumn_zero X a]
  simpa only [SSet.yonedaEquiv_const, SSet.comp_const] using
    (SSet.yonedaEquiv_naturality (SimplexCategory.σ (0 : Fin 1))
      (SSet.const a : Δ[0] ⟶ horizontalColumn X (op ⦋0⦌))).symm

/-- The underlying edge of a represented family is its image under the actual edge map. -/
@[simp]
theorem covariantRepresentableEdgeFamilyEquiv_apply_val (X : BisimplicialSet.{u}) (a : Vertex X)
    {K : SSet.{u}} (z : K ⟶ X.obj (op ⦋0⦌))
    (s : {s : K ⟶ (covariantRepresentable X a).obj (op ⦋0⦌) //
      s ≫ (covariantRepresentableProjection X a).app (op ⦋0⦌) = z}) :
    (covariantRepresentableEdgeFamilyEquiv X a z s).val =
      s.val ≫ covariantRepresentableEdgeMap X a := rfl

/-- The comparison of families commutes with substitution in the vertical parameter. -/
theorem covariantRepresentableEdgeFamilyEquiv_precomp (X : BisimplicialSet.{u}) (a : Vertex X)
    {K L : SSet.{u}} (z : K ⟶ X.obj (op ⦋0⦌)) (k : L ⟶ K)
    (s : {s : K ⟶ (covariantRepresentable X a).obj (op ⦋0⦌) //
      s ≫ (covariantRepresentableProjection X a).app (op ⦋0⦌) = z}) :
    (covariantRepresentableEdgeFamilyEquiv X a (k ≫ z)
      ⟨k ≫ s.val, by rw [Category.assoc, s.property]⟩).val =
      k ≫ (covariantRepresentableEdgeFamilyEquiv X a z s).val := Category.assoc _ _ _

end LeanFormalizations.CompleteSegalSpaces
