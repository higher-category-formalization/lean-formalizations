module

public import LeanFormalizations.Quasicategories.ArrowHomotopySmothering
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Components of the fixed-endpoint mapping simplicial set

For parallel edges of a quasicategory, equality in its homotopy category is
equivalent to an isomorphism of arrows over the endpoint identities, to the
existence of an edge in the strict mapping fiber, and to equality of components
of that fiber. See Riehl–Verity, [*Elements of ∞-Category Theory*,
Exercise 3.2.i(i)](https://math.jhu.edu/~eriehl/elements.pdf#page=86) and
Lemma 1.1.12.

The component construction uses Mathlib's [simplicial connected components][components]
by Joël Riou (copyright (c) 2026 Joël Riou). The endpoint identifications use
[Mathlib's morphisms from equations between objects][eqToHom] by Reid Barton and
Kim Morrison (copyright (c) 2018 Reid Barton). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.

[components]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/PiZero.lean#L40-L108
[eqToHom]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

open ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)

/-- The first projection of the strict endpoint fiber into the arrow simplicial set. -/
@[expose]
def cylinderMappingFiberInclusion {Q : SSet.{u}} (x y : Q _⦋0⦌) :
    cylinderMappingFiber x y ⟶ (ihom (Δ[1] : SSet.{u})).obj Q :=
  pullback.fst (arrowEndpoints Q) (SSet.const (Y := Q ⊗ Q) (x, y) : Δ[0] ⟶ Q ⊗ Q)

set_option backward.isDefEq.respectTransparency false in
private theorem inclusion_endpoints {Q : SSet.{u}} (x y : Q _⦋0⦌) :
    cylinderMappingFiberInclusion x y ≫ arrowEndpoints Q = SSet.const (Y := Q ⊗ Q) (x, y) := by
  rw [cylinderMappingFiberInclusion, pullback.condition, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem inclusion_endpoint {Q : SSet.{u}} (x y : Q _⦋0⦌) (i : Fin 2) :
    cylinderMappingFiberInclusion x y ≫ arrowEndpoint Q i =
      SSet.const (if i = 0 then x else y) := by
  have h := inclusion_endpoints x y
  fin_cases i
  · have h₀ := congrArg (· ≫ CartesianMonoidalCategory.fst Q Q) h
    rw [SSet.const_comp] at h₀
    rw [Category.assoc, arrowEndpoints, lift_fst] at h₀
    exact h₀
  · have h₁ := congrArg (· ≫ CartesianMonoidalCategory.snd Q Q) h
    rw [SSet.const_comp] at h₁
    rw [Category.assoc, arrowEndpoints, lift_snd] at h₁
    exact h₁

/-- Each vertex of the strict fiber evaluates at the specified source. -/
@[simp]
theorem cylinderMappingFiberInclusion_endpoint_zero {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (v : (cylinderMappingFiber x y) _⦋0⦌) :
    (arrowEndpoint Q 0).app _ ((cylinderMappingFiberInclusion x y).app _ v) = x := by
  have h := congrArg (fun f ↦ f.app (Opposite.op ⦋0⦌) v) (inclusion_endpoint x y 0)
  simpa using h

/-- Each vertex of the strict fiber evaluates at the specified target. -/
@[simp]
theorem cylinderMappingFiberInclusion_endpoint_one {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (v : (cylinderMappingFiber x y) _⦋0⦌) :
    (arrowEndpoint Q 1).app _ ((cylinderMappingFiberInclusion x y).app _ v) = y := by
  have h := congrArg (fun f ↦ f.app (Opposite.op ⦋0⦌) v) (inclusion_endpoint x y 1)
  simpa using h

private theorem inclusion_app_injective {Q : SSet.{u}} (x y : Q _⦋0⦌) (n : SimplexCategory) :
    Function.Injective ((cylinderMappingFiberInclusion x y).app (Opposite.op n)) := by
  intro v w h
  apply SSet.yonedaEquiv.symm.injective
  apply (homFiberAtVertexEquiv (T := Δ[n.len]) (arrowEndpoints Q) (x, y)).injective
  apply Subtype.ext
  change SSet.yonedaEquiv.symm v ≫ cylinderMappingFiberInclusion x y =
    SSet.yonedaEquiv.symm w ≫ cylinderMappingFiberInclusion x y
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h

/-- A vertex of the strict fiber represents its evaluated edge with the specified endpoints. -/
def cylinderMappingFiberVertexEdge {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (v : (cylinderMappingFiber x y) _⦋0⦌) : Q.Edge x y :=
  let e := evaluatedEdge ((cylinderMappingFiberInclusion x y).app _ v)
  Edge.mk e.edge (e.src_eq.trans (cylinderMappingFiberInclusion_endpoint_zero v))
    (e.tgt_eq.trans (cylinderMappingFiberInclusion_endpoint_one v))

set_option backward.isDefEq.respectTransparency false in
private def vertexOfEdge {Q : SSet.{u}} {x y : Q _⦋0⦌} (e : Q.Edge x y) :
    (cylinderMappingFiber x y) _⦋0⦌ := by
  let a := SSet.unitHomEquiv _ (curry' (SSet.yonedaEquiv.symm e.edge))
  have he : (evaluatedEdge a).edge = e.edge := by
    simp only [a, evaluatedEdge_edge_uncurry, Equiv.symm_apply_apply, uncurry'_curry',
      Equiv.apply_symm_apply]
  have h₀ : (arrowEndpoint Q 0).app _ a = x :=
    (evaluatedEdge a).src_eq.symm.trans ((congrArg (Q.δ 1) he).trans e.src_eq)
  have h₁ : (arrowEndpoint Q 1).app _ a = y :=
    (evaluatedEdge a).tgt_eq.symm.trans ((congrArg (Q.δ 0) he).trans e.tgt_eq)
  refine SSet.yonedaEquiv ((homFiberAtVertexEquiv (arrowEndpoints Q) (x, y)).symm
    ⟨SSet.yonedaEquiv.symm a, ?_⟩)
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact Prod.ext h₀ h₁

set_option backward.isDefEq.respectTransparency false in
private theorem inclusion_vertexOfEdge {Q : SSet.{u}} {x y : Q _⦋0⦌} (e : Q.Edge x y) :
    (cylinderMappingFiberInclusion x y).app _ (vertexOfEdge e) =
      SSet.unitHomEquiv _ (curry' (SSet.yonedaEquiv.symm e.edge)) := by
  dsimp only [vertexOfEdge]
  rw [← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv ((homFiberAtVertexEquiv (arrowEndpoints Q) (x, y)
    ((homFiberAtVertexEquiv (arrowEndpoints Q) (x, y)).symm _)).val) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Vertices of the strict mapping fiber are exactly edges with the specified endpoints. -/
def cylinderMappingFiberVertexEquiv {Q : SSet.{u}} (x y : Q _⦋0⦌) :
    (cylinderMappingFiber x y) _⦋0⦌ ≃ Q.Edge x y where
  toFun := cylinderMappingFiberVertexEdge
  invFun := vertexOfEdge
  left_inv v := by
    apply inclusion_app_injective x y ⦋0⦌
    rw [inclusion_vertexOfEdge]
    exact unitHomEquiv_curry'_evaluatedEdge _
  right_inv e := by
    apply Edge.ext
    change (evaluatedEdge ((cylinderMappingFiberInclusion x y).app _ (vertexOfEdge e))).edge = _
    rw [inclusion_vertexOfEdge, evaluatedEdge_edge_uncurry, Equiv.symm_apply_apply, uncurry'_curry',
      Equiv.apply_symm_apply]

/-- The vertex of the actual arrow simplicial set represented by an edge. -/
def arrowVertexOfEdge {Q : SSet.{u}} {x y : Q _⦋0⦌} (e : Q.Edge x y) :
    ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌ :=
  (cylinderMappingFiberInclusion x y).app _ ((cylinderMappingFiberVertexEquiv x y).symm e)

/-- The arrow vertex of an edge is obtained by currying its representing interval map. -/
theorem arrowVertexOfEdge_eq {Q : SSet.{u}} {x y : Q _⦋0⦌} (e : Q.Edge x y) :
    arrowVertexOfEdge e = SSet.unitHomEquiv _ (curry' (SSet.yonedaEquiv.symm e.edge)) :=
  inclusion_vertexOfEdge e

/-- Evaluating the arrow vertex at zero gives the source of the edge. -/
@[simp]
theorem arrowVertexOfEdge_endpoint_zero {Q : SSet.{u}} {x y : Q _⦋0⦌} (e : Q.Edge x y) :
    (arrowEndpoint Q 0).app _ (arrowVertexOfEdge e) = x :=
  cylinderMappingFiberInclusion_endpoint_zero _

/-- Evaluating the arrow vertex at one gives the target of the edge. -/
@[simp]
theorem arrowVertexOfEdge_endpoint_one {Q : SSet.{u}} {x y : Q _⦋0⦌} (e : Q.Edge x y) :
    (arrowEndpoint Q 1).app _ (arrowVertexOfEdge e) = y :=
  cylinderMappingFiberInclusion_endpoint_one _

/-- The evaluated edge of the arrow vertex has the original underlying simplex. -/
@[simp]
theorem evaluatedEdge_arrowVertexOfEdge_edge {Q : SSet.{u}} {x y : Q _⦋0⦌} (e : Q.Edge x y) :
    (evaluatedEdge (arrowVertexOfEdge e)).edge = e.edge :=
  congrArg Edge.edge ((cylinderMappingFiberVertexEquiv x y).apply_symm_apply e)

private theorem homMk_reindex {Q : SSet.{u}} {x y x' y' : Q _⦋0⦌}
    {e : Q.Edge x y} {e' : Q.Edge x' y'} (hx : x = x') (hy : y = y')
    (h : e.edge = e'.edge) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
      eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst x' y'
  rw [Edge.ext h]
  simp

/-- After the specified endpoint identifications, the evaluated class is the class of the edge. -/
theorem homMk_evaluatedEdge_arrowVertexOfEdge {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (e : Q.Edge x y) :
    homMk (evaluatedEdge (arrowVertexOfEdge e)) =
      eqToHom (congrArg HomotopyCategory.mk (arrowVertexOfEdge_endpoint_zero e)) ≫
        homMk e ≫ eqToHom (congrArg HomotopyCategory.mk (arrowVertexOfEdge_endpoint_one e).symm) :=
  homMk_reindex (arrowVertexOfEdge_endpoint_zero e) (arrowVertexOfEdge_endpoint_one e)
    (evaluatedEdge_arrowVertexOfEdge_edge e)

/-- An edge in the strict fiber evaluates at either endpoint to the degenerate simplex. -/
theorem cylinderMappingFiberEdge_endpoint {Q : SSet.{u}} {x y : Q _⦋0⦌}
    {v w : (cylinderMappingFiber x y) _⦋0⦌} (e : (cylinderMappingFiber x y).Edge v w)
    (i : Fin 2) :
    ((e.map (cylinderMappingFiberInclusion x y)).map (arrowEndpoint Q i)).edge =
      (Edge.id (if i = 0 then x else y)).edge := by
  have h := congrArg (fun f ↦ f.app (Opposite.op ⦋1⦌) e.edge) (inclusion_endpoint x y i)
  refine h.trans ?_
  change Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ =
    Q.map (SimplexCategory.σ (0 : Fin 1)).op _
  rw [SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1))]

private theorem fiberEdge_endpoint_map {Q : SSet.{u}} {x y z : Q _⦋0⦌}
    {v w : (cylinderMappingFiber x y) _⦋0⦌} (e : (cylinderMappingFiber x y).Edge v w)
    (i : Fin 2)
    (hv : (arrowEndpoint Q i).app _ ((cylinderMappingFiberInclusion x y).app _ v) = z)
    (hw : (arrowEndpoint Q i).app _ ((cylinderMappingFiberInclusion x y).app _ w) = z)
    (hz : (if i = 0 then x else y) = z) :
    (mapHomotopyCategory (arrowEndpoint Q i)).map (homMk (e.map (cylinderMappingFiberInclusion x y))) =
      eqToHom (congrArg HomotopyCategory.mk (hv.trans hw.symm)) := by
  rw [mapHomotopyCategory_map_homMk]
  have h := cylinderMappingFiberEdge_endpoint e i
  rw [hz] at h
  rw [homMk_reindex hv hw h, HomotopyCategory.homMk_id]
  simp only [Category.id_comp, eqToHom_trans]
  rfl

private theorem eq_of_identity_square {C : Type*} [Category C]
    {a b a' b' x y : C} {e f : x ⟶ y}
    (ha : a = x) (hb : b = y) (ha' : a' = x) (hb' : b' = y)
    (h : eqToHom (ha.trans ha'.symm) ≫ (eqToHom ha' ≫ f ≫ eqToHom hb'.symm) =
      (eqToHom ha ≫ e ≫ eqToHom hb.symm) ≫ eqToHom (hb.trans hb'.symm)) : e = f := by
  subst a b a' b'
  simpa using h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem homMk_eq_of_arrow_hom {Q : SSet.{u}} {x y : Q _⦋0⦌}
    {v w : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌} {e f : Q.Edge x y}
    (d : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w)
    (hv₀ : (arrowEndpoint Q 0).app _ v = x) (hv₁ : (arrowEndpoint Q 1).app _ v = y)
    (hw₀ : (arrowEndpoint Q 0).app _ w = x) (hw₁ : (arrowEndpoint Q 1).app _ w = y)
    (he : (evaluatedEdge v).edge = e.edge) (hf : (evaluatedEdge w).edge = f.edge)
    (h₀ : (mapHomotopyCategory (arrowEndpoint Q 0)).map d =
      eqToHom (congrArg HomotopyCategory.mk (hv₀.trans hw₀.symm)))
    (h₁ : (mapHomotopyCategory (arrowEndpoint Q 1)).map d =
      eqToHom (congrArg HomotopyCategory.mk (hv₁.trans hw₁.symm))) :
    homMk e = homMk f := by
  have h := evaluatedEdge_naturality d
  change _ ≫ homMk (evaluatedEdge w) = homMk (evaluatedEdge v) ≫ _ at h
  rw [h₀, h₁, homMk_reindex hw₀ hw₁ hf, homMk_reindex hv₀ hv₁ he] at h
  exact eq_of_identity_square (congrArg HomotopyCategory.mk hv₀)
    (congrArg HomotopyCategory.mk hv₁) (congrArg HomotopyCategory.mk hw₀)
    (congrArg HomotopyCategory.mk hw₁) h

private theorem homMk_eq_of_fiberEdge {Q : SSet.{u}} {x y : Q _⦋0⦌}
    {v w : (cylinderMappingFiber x y) _⦋0⦌} (d : (cylinderMappingFiber x y).Edge v w) :
    homMk (cylinderMappingFiberVertexEquiv x y v) = homMk (cylinderMappingFiberVertexEquiv x y w) :=
  homMk_eq_of_arrow_hom (homMk (d.map (cylinderMappingFiberInclusion x y)))
    (cylinderMappingFiberInclusion_endpoint_zero v) (cylinderMappingFiberInclusion_endpoint_one v)
    (cylinderMappingFiberInclusion_endpoint_zero w) (cylinderMappingFiberInclusion_endpoint_one w)
    rfl rfl
    (fiberEdge_endpoint_map d 0 (cylinderMappingFiberInclusion_endpoint_zero v)
      (cylinderMappingFiberInclusion_endpoint_zero w) (by simp))
    (fiberEdge_endpoint_map d 1 (cylinderMappingFiberInclusion_endpoint_one v)
      (cylinderMappingFiberInclusion_endpoint_one w) (by simp))

private theorem idEdge_yoneda {Q : SSet.{u}} (x : Q _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = (SSet.const x : Δ[1] ⟶ Q) := by
  rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

open SimplicialSquareGluing in
private theorem nonempty_fiberEdge_of_homMk_eq {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} {e f : Q.Edge x y} (h : homMk e = homMk f) :
    Nonempty ((cylinderMappingFiber x y).Edge ((cylinderMappingFiberVertexEquiv x y).symm e)
      ((cylinderMappingFiberVertexEquiv x y).symm f)) := by
  let c10 := Edge.CompStruct.compId e
  obtain ⟨c01⟩ := compStruct_of_homMk_comp_eq
    (show homMk (Edge.id x) ≫ homMk f = homMk e by simp [h])
  let t10 := SSet.yonedaEquiv.symm c10.simplex
  let t01 := SSet.yonedaEquiv.symm c01.simplex
  have diag : stdSimplex.δ 1 ≫ t10 = stdSimplex.δ 1 ≫ t01 := by
    simp only [t10, t01, stdSimplex.δ_comp_yonedaEquiv_symm, c10.d₁, c01.d₁]
  let square := glue t10 t01 diag
  have h₀ : leftCylinderEndpoint 0 Δ[1] ≫ square = SSet.const x := by
    rw [vertical0_glue]
    dsimp only [t01]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c01.d₂, idEdge_yoneda]
  have h₁ : leftCylinderEndpoint 1 Δ[1] ≫ square = SSet.const y := by
    rw [vertical1_glue]
    dsimp only [t10]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c10.d₀, idEdge_yoneda]
  let a := (cylinderMappingFiberHomEquiv x y).symm ⟨square, h₀, h₁⟩
  have inc : a ≫ cylinderMappingFiberInclusion x y = MonoidalClosed.curry square := by
    have he := congrArg Subtype.val ((cylinderMappingFiberHomEquiv x y).apply_symm_apply
      ⟨square, h₀, h₁⟩)
    change (cylinderMappingFiberHomEquiv x y a).val = square at he
    rw [cylinderMappingFiberHomEquiv_uncurry] at he
    exact (curry_uncurry (a ≫ cylinderMappingFiberInclusion x y)).symm.trans
      (congrArg MonoidalClosed.curry he)
  refine ⟨Edge.mk (SSet.yonedaEquiv a) ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply inclusion_app_injective x y ⦋0⦌
    rw [← SSet.yonedaEquiv_comp, Category.assoc, inc]
    rw [SSet.yonedaEquiv_comp,
      show SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) = stdSimplex.obj₀Equiv.symm 0 by
        rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const], ← horizontal_curry]
    change SSet.unitHomEquiv _ (curry' (SSet.ι₀ ≫ square)) = arrowVertexOfEdge e
    rw [horizontal0_glue]
    dsimp only [t10]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c10.d₂, arrowVertexOfEdge_eq]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply inclusion_app_injective x y ⦋0⦌
    rw [← SSet.yonedaEquiv_comp, Category.assoc, inc]
    rw [SSet.yonedaEquiv_comp,
      show SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) = stdSimplex.obj₀Equiv.symm 1 by
        rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const], ← horizontal_curry]
    change SSet.unitHomEquiv _ (curry' (SSet.ι₁ ≫ square)) = arrowVertexOfEdge f
    rw [horizontal1_glue]
    dsimp only [t01]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, c01.d₀, arrowVertexOfEdge_eq]

/-- Equality of homotopy classes is equivalent to the existence of an edge in the strict fiber. -/
theorem homMk_eq_iff_nonempty_cylinderMappingFiberEdge {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (e f : Q.Edge x y) :
    homMk e = homMk f ↔
      Nonempty ((cylinderMappingFiber x y).Edge ((cylinderMappingFiberVertexEquiv x y).symm e)
        ((cylinderMappingFiberVertexEquiv x y).symm f)) := by
  refine ⟨nonempty_fiberEdge_of_homMk_eq, ?_⟩
  rintro ⟨d⟩
  simpa only [Equiv.apply_symm_apply] using homMk_eq_of_fiberEdge d

/-- The homotopy class detects a homotopy with degenerate source side. -/
theorem homotopic_iff_homMk_eq {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (e f : Q.Edge x y) :
    Nonempty (Edge.CompStruct (Edge.id x) e f) ↔ homMk e = homMk f := by
  constructor
  · rintro ⟨t⟩
    simpa using HomotopyCategory.homMk_comp_homMk t
  · intro h
    exact compStruct_of_homMk_comp_eq (by simpa using h)

/-- Equality of classes is equivalent to an isomorphism of arrow vertices whose two
endpoint evaluations are identities after identifying their respective endpoints. -/
theorem homMk_eq_iff_exists_arrowIso_over_id {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (e f : Q.Edge x y) :
    homMk e = homMk f ↔
      ∃ j : HomotopyCategory.mk (arrowVertexOfEdge e) ≅ HomotopyCategory.mk (arrowVertexOfEdge f),
        (mapHomotopyCategory (arrowEndpoint Q 0)).mapIso j =
          eqToIso (congrArg HomotopyCategory.mk
            ((arrowVertexOfEdge_endpoint_zero e).trans (arrowVertexOfEdge_endpoint_zero f).symm)) ∧
        (mapHomotopyCategory (arrowEndpoint Q 1)).mapIso j =
          eqToIso (congrArg HomotopyCategory.mk
            ((arrowVertexOfEdge_endpoint_one e).trans (arrowVertexOfEdge_endpoint_one f).symm)) := by
  constructor
  · intro h
    obtain ⟨d⟩ := (homMk_eq_iff_nonempty_cylinderMappingFiberEdge e f).mp h
    let k := homMk (d.map (cylinderMappingFiberInclusion x y))
    have h₀ := fiberEdge_endpoint_map d 0 (arrowVertexOfEdge_endpoint_zero e)
      (arrowVertexOfEdge_endpoint_zero f) (by simp)
    have h₁ := fiberEdge_endpoint_map d 1 (arrowVertexOfEdge_endpoint_one e)
      (arrowVertexOfEdge_endpoint_one f) (by simp)
    have : IsIso ((comparison Q).map k).left := by
      rw [comparison_map_left, h₀]
      exact inferInstanceAs (IsIso (eqToIso (congrArg HomotopyCategory.mk
        ((arrowVertexOfEdge_endpoint_zero e).trans (arrowVertexOfEdge_endpoint_zero f).symm))).hom)
    have : IsIso ((comparison Q).map k).right := by
      rw [comparison_map_right, h₁]
      exact inferInstanceAs (IsIso (eqToIso (congrArg HomotopyCategory.mk
        ((arrowVertexOfEdge_endpoint_one e).trans (arrowVertexOfEdge_endpoint_one f).symm))).hom)
    have := Arrow.isIso_of_isIso_left_of_isIso_right ((comparison Q).map k)
    have := comparison_reflectsIsomorphisms Q
    have hk : IsIso k := isIso_of_reflects_iso k (comparison Q)
    exact ⟨@asIso _ _ _ _ k hk, Iso.ext h₀, Iso.ext h₁⟩
  · rintro ⟨j, h₀, h₁⟩
    exact homMk_eq_of_arrow_hom j.hom
      (arrowVertexOfEdge_endpoint_zero e) (arrowVertexOfEdge_endpoint_one e)
      (arrowVertexOfEdge_endpoint_zero f) (arrowVertexOfEdge_endpoint_one f)
      (evaluatedEdge_arrowVertexOfEdge_edge e) (evaluatedEdge_arrowVertexOfEdge_edge f)
      (congrArg Iso.hom h₀) (congrArg Iso.hom h₁)

/-- Components of the strict mapping fiber are the homotopy classes of its represented edges. -/
def cylinderMappingFiberComponentsEquiv {Q : SSet.{u}} [Q.Quasicategory] (x y : Q _⦋0⦌) :
    π₀ (cylinderMappingFiber x y) ≃ (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  refine Equiv.ofBijective (π₀.lift (fun v ↦ homMk (cylinderMappingFiberVertexEquiv x y v))
    (fun _ _ d ↦ homMk_eq_of_fiberEdge d)) ⟨?_, ?_⟩
  · intro c₁ c₂ h
    induction c₁ using π₀.rec with | mk v => ?_
    induction c₂ using π₀.rec with | mk w => ?_
    obtain ⟨d⟩ := (homMk_eq_iff_nonempty_cylinderMappingFiberEdge
      (cylinderMappingFiberVertexEquiv x y v) (cylinderMappingFiberVertexEquiv x y w)).mp h
    simpa only [Equiv.symm_apply_apply] using π₀.sound d
  · intro g
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom g
    exact ⟨π₀.mk ((cylinderMappingFiberVertexEquiv x y).symm e),
      (congrArg homMk ((cylinderMappingFiberVertexEquiv x y).apply_symm_apply e)).trans he⟩

set_option backward.isDefEq.respectTransparency false in
/-- The component bijection evaluates the edge represented by the chosen vertex. -/
@[simp]
theorem cylinderMappingFiberComponentsEquiv_mk {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (v : (cylinderMappingFiber x y) _⦋0⦌) :
    cylinderMappingFiberComponentsEquiv x y (π₀.mk v) = homMk (cylinderMappingFiberVertexEquiv x y v) := by
  rw [cylinderMappingFiberComponentsEquiv, Equiv.ofBijective_apply, π₀.lift_mk]

/-- Parallel edges represent equal classes exactly when their fiber vertices lie in one component. -/
theorem homMk_eq_iff_cylinderMappingFiber_component_eq {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (e f : Q.Edge x y) :
    homMk e = homMk f ↔
      π₀.mk ((cylinderMappingFiberVertexEquiv x y).symm e) =
        π₀.mk ((cylinderMappingFiberVertexEquiv x y).symm f) := by
  rw [← (cylinderMappingFiberComponentsEquiv x y).apply_eq_iff_eq]
  simp only [cylinderMappingFiberComponentsEquiv_mk, Equiv.apply_symm_apply]

private theorem unitHomEquiv_symm_comp {Q R : SSet.{u}} (f : Q ⟶ R) (v : Q _⦋0⦌) :
    (SSet.unitHomEquiv R).symm (f.app _ v) = (SSet.unitHomEquiv Q).symm v ≫ f := by
  apply (SSet.unitHomEquiv R).injective
  rw [Equiv.apply_symm_apply]
  exact congrArg (f.app _) ((SSet.unitHomEquiv Q).apply_symm_apply v).symm

private theorem vertexEdge_edge_eq {Q : SSet.{u}} {x y : Q _⦋0⦌}
    (v : (cylinderMappingFiber x y) _⦋0⦌) :
    (cylinderMappingFiberVertexEquiv x y v).edge = SSet.yonedaEquiv
      ((ρ_ (Δ[1] : SSet.{u})).inv ≫
        (cylinderMappingFiberHomEquiv x y ((SSet.unitHomEquiv _).symm v)).val) := by
  change (evaluatedEdge ((cylinderMappingFiberInclusion x y).app _ v)).edge = _
  rw [evaluatedEdge_edge_uncurry, uncurry', cylinderMappingFiberHomEquiv_uncurry,
    unitHomEquiv_symm_comp]
  rfl

/-- The edge represented by an image vertex is the image of the represented edge. -/
theorem cylinderMappingFiberVertexEquiv_naturality {Q R : SSet.{u}} (m : Q ⟶ R)
    {x y : Q _⦋0⦌} (v : (cylinderMappingFiber x y) _⦋0⦌) :
    cylinderMappingFiberVertexEquiv (m.app _ x) (m.app _ y)
      ((cylinderMappingFiberMap m x y).app _ v) =
      (cylinderMappingFiberVertexEquiv x y v).map m := by
  apply Edge.ext
  rw [Edge.map_edge, vertexEdge_edge_eq, vertexEdge_edge_eq, unitHomEquiv_symm_comp,
    cylinderMappingFiberMap_homEquiv, ← SSet.yonedaEquiv_comp, Category.assoc]

/-- The component bijection commutes with the actual mapping fiber map of an ambient map. -/
theorem cylinderMappingFiberComponentsEquiv_naturality {Q R : SSet.{u}}
    [Q.Quasicategory] [R.Quasicategory] (m : Q ⟶ R) (x y : Q _⦋0⦌)
    (c : π₀ (cylinderMappingFiber x y)) :
    cylinderMappingFiberComponentsEquiv (m.app _ x) (m.app _ y)
      (mapπ₀ (cylinderMappingFiberMap m x y) c) =
      (mapHomotopyCategory m).map (cylinderMappingFiberComponentsEquiv x y c) := by
  induction c using π₀.rec with | mk v => ?_
  simp only [mapπ₀_mk, cylinderMappingFiberComponentsEquiv_mk,
    cylinderMappingFiberVertexEquiv_naturality, mapHomotopyCategory_map_homMk]

end

end LeanFormalizations.Quasicategories
