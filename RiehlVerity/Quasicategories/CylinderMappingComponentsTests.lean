module

import LeanFormalizations.Quasicategories.CylinderMappingComponents
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Isomorphisms with and without fixed endpoints

In the nerve of the one-object group of permutations of a two-element set,
the identity and the transposition are isomorphic objects of the arrow
quasicategory. They become equal under a constant map. Before that map they
belong to different components of the fixed-endpoint mapping space.

See [Riehl–Verity, Elements, Exercise 3.2.i(i)](https://math.jhu.edu/~eriehl/elements.pdf#page=86).

Mathlib APIs under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [One-object categories][one] by Yury Kudryashov (copyright 2019) and
  [transpositions][swap] by Leonardo de Moura and Mario Carneiro (copyright
  2015 Microsoft Corporation).
* [Nerve edges][nerve] by Joël Riou (copyright 2022), [nerve quasicategories][qc]
  by Johan Commelin, Emily Riehl and Nick Ward (copyright 2024 Nick Ward),
  [edge classes][h] by Mario Carneiro, Emily Riehl and Joël Riou
  (copyright 2024 Mario Carneiro and Emily Riehl).
* [Arrow isomorphisms][arrow] by Markus Himmel (copyright 2020) and
  [full functors][full] by Kim Morrison (copyright 2018).

[one]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/SingleObj.lean#L50-L75
[swap]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Basic.lean#L632-L649
[nerve]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L182-L226
[qc]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean#L27-L34
[h]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L278-L291
[arrow]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L215-L226
[full]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L76-L90
-/

open CategoryTheory SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories ArrowHomotopyComparison
open scoped Simplicial

namespace LeanFormalizations.CylinderMappingComponentsTests

noncomputable section

universe u

private abbrev C := SingleObj (Equiv.Perm Bool)

private abbrev pt : C := SingleObj.star _

private abbrev τ : pt ⟶ pt := Equiv.swap false true

private abbrev Q := nerve C
private abbrev x : Q _⦋0⦌ := nerveEquiv.symm pt

private abbrev a : Q.Edge x x := nerve.edgeMk (𝟙 pt)
private abbrev b : Q.Edge x x := nerve.edgeMk τ

private theorem distinct : homMk a ≠ homMk b := by
  intro h
  have h' : homMk a ≫ homMk a = homMk b := by
    rw [← h]
    simp [a, HomotopyCategory.homMk_id]
  have h'' := (nerve.nonempty_compStruct_iff (𝟙 pt) (𝟙 pt) τ).mp
    (compStruct_of_homMk_comp_eq h')
  exact Bool.noConfusion (congrArg (fun f : Equiv.Perm Bool => f false) h'')

private theorem square : homMk b ≫ homMk b = homMk a := by
  have h : τ ≫ τ = 𝟙 pt := by
    change (Equiv.swap false true : Equiv.Perm Bool) * Equiv.swap false true = 1
    ext z
    cases z <;> rfl
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff τ τ (𝟙 pt)).mpr h
  exact HomotopyCategory.homMk_comp_homMk t

private def twist : HomotopyCategory.mk x ≅ HomotopyCategory.mk x where
  hom := homMk b
  inv := homMk b
  hom_inv_id := square.trans (by simp [a, HomotopyCategory.homMk_id])
  inv_hom_id := square.trans (by simp [a, HomotopyCategory.homMk_id])

private def ambient : Arrow.mk (homMk a) ≅ Arrow.mk (homMk b) :=
  Arrow.isoMk (Iso.refl _) twist (by
    change 𝟙 _ ≫ homMk b = homMk a ≫ homMk b
    simp [a, HomotopyCategory.homMk_id])

private theorem liftIso {T U : Type*} [Category T] [Category U] (F : T ⥤ U)
    [F.Full] [F.ReflectsIsomorphisms] {s t : T} (i : F.obj s ≅ F.obj t) : Nonempty (s ≅ t) := by
  have : IsIso (F.map (F.preimage i.hom)) := by rw [F.map_preimage]; infer_instance
  have := isIso_of_reflects_iso (F.preimage i.hom) F
  exact ⟨asIso (F.preimage i.hom)⟩

private abbrev collapse : Q ⟶ Q := SSet.const x

private theorem collapsed : a.map collapse = b.map collapse := by
  apply Edge.ext
  rfl

private theorem comparison_value (e : Q.Edge x x) (v : ((ihom (Δ[1] : SSet.{0})).obj Q) _⦋0⦌)
    (h : (evaluatedEdge v).edge = e.edge) :
    (comparison Q).obj (HomotopyCategory.mk v) = Arrow.mk (homMk e) := by
  rw [comparison_obj_mk]
  exact SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    (evaluatedEdge v).toTruncated e.toTruncated h

private theorem ambientIso (v w : ((ihom (Δ[1] : SSet.{0})).obj Q) _⦋0⦌)
    (hv : (evaluatedEdge v).edge = a.edge) (hw : (evaluatedEdge w).edge = b.edge) :
    Nonempty (HomotopyCategory.mk v ≅ HomotopyCategory.mk w) := by
  have := comparison_full Q
  have := comparison_reflectsIsomorphisms Q
  exact liftIso (comparison Q) (eqToIso (comparison_value a v hv) ≪≫ ambient ≪≫
    (eqToIso (comparison_value b w hw)).symm)

private abbrev vertex (e : Q.Edge x x) := (cylinderMappingFiberVertexEquiv x x).symm e

/-- The transposition gives an isomorphism in the arrow quasicategory.
The two vertices of the strict fiber lie in distinct components. -/
theorem movingEndpoints :
    Nonempty (HomotopyCategory.mk (arrowVertexOfEdge a) ≅
      HomotopyCategory.mk (arrowVertexOfEdge b)) ∧
    ¬ Nonempty ((cylinderMappingFiber x x).Edge (vertex a) (vertex b)) ∧
    π₀.mk (vertex a) ≠ π₀.mk (vertex b) := by
  refine ⟨ambientIso _ _ (evaluatedEdge_arrowVertexOfEdge_edge a)
    (evaluatedEdge_arrowVertexOfEdge_edge b), ?_, ?_⟩
  · exact fun h => distinct ((homMk_eq_iff_nonempty_cylinderMappingFiberEdge a b).mpr h)
  · exact fun h => distinct ((homMk_eq_iff_cylinderMappingFiber_component_eq a b).mpr h)

/-- The actual map of mapping spaces induced by the constant functor
identifies the two components. The image pair has an edge over identities. -/
theorem collapsedComponents :
    mapπ₀ (cylinderMappingFiberMap collapse x x) (π₀.mk (vertex a)) =
      mapπ₀ (cylinderMappingFiberMap collapse x x) (π₀.mk (vertex b)) ∧
    Nonempty ((cylinderMappingFiber x x).Edge (vertex (a.map collapse))
      (vertex (b.map collapse))) := by
  constructor
  · apply (cylinderMappingFiberComponentsEquiv _ _).injective
    rw [cylinderMappingFiberComponentsEquiv_naturality,
      cylinderMappingFiberComponentsEquiv_naturality,
      cylinderMappingFiberComponentsEquiv_mk, cylinderMappingFiberComponentsEquiv_mk]
    simp only [vertex, Equiv.apply_symm_apply, mapHomotopyCategory_map_homMk, collapsed]
  · apply (homMk_eq_iff_nonempty_cylinderMappingFiberEdge _ _).mp
    rw [collapsed]

/-- Neither endpoint may move in the isomorphism criterion. -/
theorem noIsoOverIdentities :
    ¬ ∃ j : HomotopyCategory.mk (arrowVertexOfEdge a) ≅ HomotopyCategory.mk (arrowVertexOfEdge b),
      (mapHomotopyCategory (arrowEndpoint Q 0)).mapIso j =
        eqToIso (congrArg HomotopyCategory.mk
          ((arrowVertexOfEdge_endpoint_zero a).trans (arrowVertexOfEdge_endpoint_zero b).symm)) ∧
      (mapHomotopyCategory (arrowEndpoint Q 1)).mapIso j =
        eqToIso (congrArg HomotopyCategory.mk
          ((arrowVertexOfEdge_endpoint_one a).trans (arrowVertexOfEdge_endpoint_one b).symm)) :=
  fun h => distinct ((homMk_eq_iff_exists_arrowIso_over_id a b).mpr h)

/-- Two triangles with a common diagonal and a common invertible first
edge yield a path with fixed endpoints between the remaining edges. -/
theorem pathFromTriangles {R : SSet.{u}} [R.Quasicategory] {z s t : R _⦋0⦌}
    {i : R.Edge z s} [IsIso (homMk i)] {e f : R.Edge s t} {d : R.Edge z t}
    (l : i.CompStruct e d) (r : i.CompStruct f d) :
    Nonempty ((cylinderMappingFiber s t).Edge ((cylinderMappingFiberVertexEquiv s t).symm e)
      ((cylinderMappingFiberVertexEquiv s t).symm f)) := by
  apply (homMk_eq_iff_nonempty_cylinderMappingFiberEdge e f).mp
  apply (cancel_epi (homMk i)).mp
  exact (HomotopyCategory.homMk_comp_homMk l).trans
    (HomotopyCategory.homMk_comp_homMk r).symm

end

end LeanFormalizations.CylinderMappingComponentsTests
