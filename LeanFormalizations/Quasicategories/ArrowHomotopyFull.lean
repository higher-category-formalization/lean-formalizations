module

public import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Fullness of the arrow homotopy-category comparison

Riehl–Verity, [*Elements of ∞-Category Theory*, Lemma 3.1.1(ii)](https://math.jhu.edu/~eriehl/elements.pdf#page=79).
Choose edge representatives for the two components of a commutative square and their common
composite. Two composition triangles with that diagonal glue to a map from the simplicial
tensor square. Currying gives a single edge between the specified vertices of the arrow
simplicial set.

The proof uses Mathlib's
[composition witnesses for truncated quasicategories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean#L269-L296)
by Julian Komaromy and Joël Riou (copyright (c) 2025 Julian Komaromy), and the
[edge operations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L75-L119)
and [composition structures](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L165-L202)
by Joël Riou and Arnoud van der Leer (copyright (c) 2025 Joël Riou).
The [map on edge classes induced by a lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L389-L394)
and the [homotopy-category constructors and induced functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L547-L604)
are by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro
and Emily Riehl).

The boundary computations use the
[interval cofaces](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L237-L247)
and [simplicial Yoneda comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L307-L340)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison),
the [vertex equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
and [simplicial endpoint inclusions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L174-L214)
by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou), and the
[cartesian pairing and extensionality lemmas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L233-L259)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier (copyright (c) 2019 Kim Morrison
and Adam Topaz). The [naturality of currying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L160-L162)
and the [closed adjunction with the tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L452-L470)
are by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright (c) 2020 Kim Morrison).

The [arrow morphism extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L61-L65)
and [commutativity equation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L106-L111)
are by Markus Himmel (copyright (c) 2020 Markus Himmel), and
[functor fullness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L42-L45)
is by Kim Morrison (copyright (c) 2018 Kim Morrison). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.ArrowHomotopyComparison

open SSet.HomotopyCategory (homMk)
open SimplicialSquareGluing

/-- In a quasicategory, a composition equation between the homotopy classes of three
specified edges is witnessed by a 2-simplex with exactly those edges. -/
theorem compStruct_of_homMk_comp_eq {Q : SSet.{u}} [Q.Quasicategory]
    {x y z : Q _⦋0⦌} {e : Q.Edge x y} {f : Q.Edge y z} {g : Q.Edge x z}
    (h : homMk e ≫ homMk f = homMk g) : Nonempty (Edge.CompStruct e f g) := by
  have map_homMk {a b : Q _⦋0⦌} (k : Q.Edge a b) :
      (toEdgeHomotopyCategory Q).map (homMk k) =
        Truncated.HomotopyCategory₂.homMk k.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _
      (fun x ↦ Truncated.HomotopyCategory₂.homMk_id (.mk x))
      (fun t ↦ t.homotopyCategory₂_fac) k.toTruncated
  have h' := congrArg (toEdgeHomotopyCategory Q).map h
  rw [Functor.map_comp, map_homMk, map_homMk, map_homMk] at h'
  obtain ⟨t⟩ := Truncated.Edge.CompStruct.nonempty_iff.mpr h'
  exact ⟨Edge.CompStruct.ofTruncated t⟩

/-- A vertex of a curried cylinder is obtained by restricting to its horizontal slice. -/
theorem horizontal_curry {Q : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Q) (i : Fin 2) :
    SSet.unitHomEquiv _ (curry' (lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ f)) =
        (MonoidalClosed.curry f).app _ (stdSimplex.obj₀Equiv.symm i) := by
  let e := (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm (stdSimplex.obj₀Equiv.symm i)
  have he : (ρ_ (Δ[1] : SSet.{u})).hom ≫
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
        (Δ[1] : SSet.{u}) ◁ e := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [curry', ← Category.assoc, he, MonoidalClosed.curry_natural_left]
  change (MonoidalClosed.curry f).app _ (SSet.unitHomEquiv _ e) = _
  rw [show SSet.unitHomEquiv _ e = stdSimplex.obj₀Equiv.symm i from Equiv.apply_symm_apply _ _]

/-- Currying the evaluated interval map recovers the arrow vertex. -/
theorem unitHomEquiv_curry'_evaluatedEdge {Q : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌) :
    SSet.unitHomEquiv _ (curry' (SSet.yonedaEquiv.symm (evaluatedEdge v).edge)) = v := by
  rw [evaluatedEdge_edge_uncurry, Equiv.symm_apply_apply, curry'_uncurry', Equiv.apply_symm_apply]

/-- A morphism between the comparison images of two vertices lifts to one edge
between the specified vertices. -/
theorem exists_edge_of_comparison_hom {Q : SSet.{u}} [Q.Quasicategory]
    {v w : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌}
    (s : (comparison Q).obj (HomotopyCategory.mk v) ⟶
      (comparison Q).obj (HomotopyCategory.mk w)) :
    ∃ e : ((ihom (Δ[1] : SSet.{u})).obj Q).Edge v w,
      (comparison Q).map (homMk e) = s := by
  let v₀ := (arrowEndpoint Q 0).app _ v
  let v₁ := (arrowEndpoint Q 1).app _ v
  let w₀ := (arrowEndpoint Q 0).app _ w
  let w₁ := (arrowEndpoint Q 1).app _ w
  obtain ⟨left, hl⟩ := exists_edge_of_homotopyCategory_hom
    (x := HomotopyCategory.mk v₀) (y := HomotopyCategory.mk w₀) s.left
  obtain ⟨right, hr⟩ := exists_edge_of_homotopyCategory_hom
    (x := HomotopyCategory.mk v₁) (y := HomotopyCategory.mk w₁) s.right
  obtain ⟨diagonalEdge, hd⟩ := exists_edge_of_homotopyCategory_hom
    (x := HomotopyCategory.mk v₀) (y := HomotopyCategory.mk w₁)
    (s.left ≫ homMk (evaluatedEdge w))
  -- Both paths around the square represent the chosen diagonal.
  have h10 : homMk (evaluatedEdge v) ≫ homMk right = homMk diagonalEdge := by
    exact (congrArg (homMk (evaluatedEdge v) ≫ ·) hr).trans (s.w.symm.trans hd.symm)
  have h01 : homMk left ≫ homMk (evaluatedEdge w) = homMk diagonalEdge := by
    exact (congrArg (· ≫ homMk (evaluatedEdge w)) hl).trans hd.symm
  obtain ⟨c10⟩ := compStruct_of_homMk_comp_eq h10
  obtain ⟨c01⟩ := compStruct_of_homMk_comp_eq h01
  let t10 := SSet.yonedaEquiv.symm c10.simplex
  let t01 := SSet.yonedaEquiv.symm c01.simplex
  have h : stdSimplex.δ 1 ≫ t10 = stdSimplex.δ 1 ≫ t01 := by
    simp only [t10, t01, stdSimplex.δ_comp_yonedaEquiv_symm, c10.d₁, c01.d₁]
    rfl
  let square := glue t10 t01 h
  let edge := SSet.yonedaEquiv (MonoidalClosed.curry square)
  -- Restrict along the two horizontal edges to recover the source and target vertices.
  have src : ((ihom (Δ[1] : SSet.{u})).obj Q).δ 1 edge = v := by
    dsimp only [edge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    rw [show SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 0 by
      rw [stdSimplex.δ_one_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
      simp]
    change (MonoidalClosed.curry square).app _ (stdSimplex.obj₀Equiv.symm 0) = v
    rw [← horizontal_curry]
    change SSet.unitHomEquiv _ (curry' (SSet.ι₀ ≫ square)) = v
    simp only [square, horizontal0_glue, t10, stdSimplex.δ_comp_yonedaEquiv_symm, c10.d₂]
    exact unitHomEquiv_curry'_evaluatedEdge v
  have tgt : ((ihom (Δ[1] : SSet.{u})).obj Q).δ 0 edge = w := by
    dsimp only [edge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    rw [show SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) =
        stdSimplex.obj₀Equiv.symm 1 by
      rw [stdSimplex.δ_zero_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
      simp]
    change (MonoidalClosed.curry square).app _ (stdSimplex.obj₀Equiv.symm 1) = w
    rw [← horizontal_curry]
    change SSet.unitHomEquiv _ (curry' (SSet.ι₁ ≫ square)) = w
    simp only [square, horizontal1_glue, t01, stdSimplex.δ_comp_yonedaEquiv_symm, c01.d₀]
    exact unitHomEquiv_curry'_evaluatedEdge w
  let e := Edge.mk edge src tgt
  -- Evaluating at either endpoint restricts the square to the corresponding vertical edge.
  refine ⟨e, Arrow.hom_ext _ _ ?_ ?_⟩
  · rw [comparison_map_left, mapHomotopyCategory_map_homMk, ← hl]
    congr 1
    apply Edge.ext
    change (arrowEndpoint Q 0).app _ (SSet.yonedaEquiv (MonoidalClosed.curry square)) = left.edge
    rw [← SSet.yonedaEquiv_comp, curry_arrowEndpoint]
    simp only [square, vertical0_glue, t01, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      c01.d₂]
  · rw [comparison_map_right, mapHomotopyCategory_map_homMk, ← hr]
    congr 1
    apply Edge.ext
    change (arrowEndpoint Q 1).app _ (SSet.yonedaEquiv (MonoidalClosed.curry square)) = right.edge
    rw [← SSet.yonedaEquiv_comp, curry_arrowEndpoint]
    simp only [square, vertical1_glue, t10, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      c10.d₀]
    rfl

/-- The canonical comparison from the homotopy category of the arrow simplicial set
to the arrow category of the homotopy category of a quasicategory is full. -/
theorem comparison_full (Q : SSet.{u}) [Q.Quasicategory] : (comparison Q).Full := by
  constructor
  intro x y s
  obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨w, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨e, he⟩ := exists_edge_of_comparison_hom s
  exact ⟨homMk e, he⟩

end LeanFormalizations.Quasicategories.ArrowHomotopyComparison
