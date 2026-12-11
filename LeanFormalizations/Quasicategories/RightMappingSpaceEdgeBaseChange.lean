module

public import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
public import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Right mapping spaces after restriction to an edge

In the base-change step of HTT Proposition 2.4.4.2, the map defining a
right mapping-space fiber is restricted along the standard simplex
classifying the base edge. The right mapping simplicial set of that
standard simplex at its endpoints is terminal. The actual mapping-space
pullback identifies the resulting right mapping space with the strict
fiber at the specified edge.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The vertex corresponding to an actual map from the standard edge
with specified source and target. -/
noncomputable def rightMappingSpaceEdgePoint {Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ Y)
    {x y : Y _⦋0⦌}
    (hx : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = x)
    (hy : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y) :
    (rightMappingSpace x y) _⦋0⦌ :=
  (rightMappingSpaceVertexEquiv x y).symm
    (SSet.Edge.mk (SSet.yonedaEquiv e)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const, hx])
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const, hy]))

/-- The edge underlying the point of a right mapping space is the
simplex represented by the given map. -/
theorem rightMappingSpaceEdgePoint_edge {Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ Y)
    {x y : Y _⦋0⦌}
    (hx : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = x)
    (hy : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y) :
    (rightMappingSpaceVertexEquiv x y (rightMappingSpaceEdgePoint e hx hy)).edge =
      SSet.yonedaEquiv e := by
  simp [rightMappingSpaceEdgePoint]

private theorem rightMappingSpaceMapTo_vertex_edge {X Y : SSet.{u}} (p : X ⟶ Y)
    (x y : X _⦋0⦌) {x' y' : Y _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = x') (hy : p.app (op ⦋0⦌) y = y')
    (v : (rightMappingSpace x y) _⦋0⦌) :
    (rightMappingSpaceVertexEquiv x' y'
      ((rightMappingSpaceMapTo p x y hx hy).app (op ⦋0⦌) v)).edge =
        p.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv x y v).edge := by
  let e := simplicialJoinStdIso.{u} 0 0
  change SSet.yonedaEquiv (e.inv ≫ (rightMappingSpaceHomEquiv _ _ _
      (SSet.yonedaEquiv.symm ((rightMappingSpaceMapTo p x y hx hy).app _ v))).val) =
    p.app _ (SSet.yonedaEquiv (e.inv ≫
      (rightMappingSpaceHomEquiv _ _ _ (SSet.yonedaEquiv.symm v)).val))
  rw [← SSet.yonedaEquiv_symm_comp, rightMappingSpaceMapTo_homEquiv,
    ← Category.assoc, SSet.yonedaEquiv_comp]

private theorem edgeBaseChangeEndpoint {P X Y : SSet.{u}} {a : P ⟶ X}
    {b : P ⟶ (Δ[1] : SSet.{u})} {p : X ⟶ Y} {e : (Δ[1] : SSet.{u}) ⟶ Y}
    (h : IsPullback a b p e) (x : P _⦋0⦌) {i : Fin 2}
    (hx : b.app (op ⦋0⦌) x = SSet.stdSimplex.obj₀Equiv.symm i) :
    e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = p.app (op ⦋0⦌) (a.app (op ⦋0⦌) x) :=
  (congrArg (fun v ↦ e.app (op ⦋0⦌) v) hx.symm).trans
    (congrArg (fun k : P ⟶ Y ↦ k.app (op ⦋0⦌) x) h.w.symm)

/-- After pullback along an edge, the right mapping space at vertices above
its two endpoints is the strict fiber over that edge of the original map
on right mapping spaces (the base-change step of HTT Proposition 2.4.4.2). -/
theorem isPullback_rightMappingSpaceMap_of_edge {P X Y : SSet.{u}} {a : P ⟶ X}
    {b : P ⟶ (Δ[1] : SSet.{u})} {p : X ⟶ Y} {e : (Δ[1] : SSet.{u}) ⟶ Y}
    (h : IsPullback a b p e) (x y : P _⦋0⦌)
    (hx : b.app (op ⦋0⦌) x = SSet.stdSimplex.obj₀Equiv.symm 0)
    (hy : b.app (op ⦋0⦌) y = SSet.stdSimplex.obj₀Equiv.symm 1) :
    IsPullback (rightMappingSpaceMap a x y)
      (SSet.stdSimplex.isTerminalObj₀.from (rightMappingSpace x y))
      (rightMappingSpaceMap p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y))
      (SSet.const (rightMappingSpaceEdgePoint e
        ((congrArg (fun v ↦ e.app (op ⦋0⦌) v) hx.symm).trans
          (congrArg (fun k : P ⟶ Y ↦ k.app (op ⦋0⦌) x) h.w.symm))
        ((congrArg (fun v ↦ e.app (op ⦋0⦌) v) hy.symm).trans
          (congrArg (fun k : P ⟶ Y ↦ k.app (op ⦋0⦌) y) h.w.symm)))) := by
  let bx := b.app (op ⦋0⦌) x
  let by' := b.app (op ⦋0⦌) y
  let V := rightMappingSpace bx by'
  let qx := congrArg (fun k : P ⟶ Y ↦ k.app (op ⦋0⦌) x) h.w.symm
  let qy := congrArg (fun k : P ⟶ Y ↦ k.app (op ⦋0⦌) y) h.w.symm
  let g := rightMappingSpaceMapTo e bx by' qx qy
  let v := rightMappingSpaceEdgePoint (𝟙 (Δ[1] : SSet.{u})) hx.symm hy.symm
  let point := rightMappingSpaceEdgePoint e
    (edgeBaseChangeEndpoint h x hx) (edgeBaseChangeEndpoint h y hy)
  have hV : IsTerminal V := by
    change IsTerminal (rightMappingSpace (b.app (op ⦋0⦌) x) (b.app (op ⦋0⦌) y))
    rw [hx, hy]
    exact isTerminal_rightMappingSpace_stdSimplex (by decide : (0 : Fin 2) ≤ 1)
  let comparison := hV.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have point_eq : g.app (op ⦋0⦌) v = point := by
    apply (rightMappingSpaceVertexEquiv _ _).injective
    apply SSet.Edge.ext
    dsimp only [g, v, point]
    rw [rightMappingSpaceMapTo_vertex_edge, rightMappingSpaceEdgePoint_edge,
      rightMappingSpaceEdgePoint_edge, ← SSet.yonedaEquiv_comp, Category.id_comp]
  refine (isPullback_rightMappingSpaceMap h x y).of_iso'
    (Iso.refl _) (Iso.refl _) comparison.symm (Iso.refl _) (by simp)
    (hV.hom_ext _ _) (by simp) ?_
  change comparison.inv ≫ g = SSet.const point ≫ 𝟙 _
  rw [hV.hom_ext comparison.inv (SSet.const v), SSet.const_comp, point_eq, Category.comp_id]

end LeanFormalizations.Quasicategories
