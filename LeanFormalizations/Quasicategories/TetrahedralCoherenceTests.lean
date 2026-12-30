module

import LeanFormalizations.Quasicategories.TetrahedralCoherence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.TetrahedralCoherenceTests

-- The actual prescribed boundary maps, with vertex/edge labels unchanged.
example {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌}
    {e₀₁ : X.Edge x₀ x₁} {e₁₂ : X.Edge x₁ x₂} {e₀₂ : X.Edge x₀ x₂}
    (b : (∂Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : yonedaEquiv (boundary.ι 2 ≫ b) = e₀₁.edge)
    (h₀ : yonedaEquiv (boundary.ι 0 ≫ b) = e₁₂.edge)
    (h₁ : yonedaEquiv (boundary.ι 1 ≫ b) = e₀₂.edge)
    (t : Δ[2] ⟶ X) (ht : ∂Δ[2].ι ≫ t = b) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) :=
  (literalTriangle_extension_iff b h₂ h₀ h₁).2 ⟨t, ht⟩

private abbrev LoopCat := SingleObj ℕ
private abbrev star : LoopCat := SingleObj.star ℕ

private def loop (n : ℕ) :
    (nerve LoopCat).Edge (nerveEquiv.symm star) (nerveEquiv.symm star) :=
  nerve.edgeMk (n : star ⟶ star)

private theorem loop_triangle_iff (a b c : ℕ) :
    Nonempty (Edge.CompStruct (loop a) (loop b) (loop c)) ↔ b * a = c :=
  nerve.nonempty_compStruct_iff (C := LoopCat) (x₀ := star) (x₁ := star) (x₂ := star)
    (a : star ⟶ star) (b : star ⟶ star) (c : star ⟶ star)

-- Both fixed triangles, with nonidentity moving loops, are present.
-- The exact same long diagonal is allowed on both remaining faces.
example : Nonempty (Edge.CompStruct (loop 6) (loop 5) (loop 30)) ↔
    Nonempty (Edge.CompStruct (loop 2) (loop 15) (loop 30)) := by
  obtain ⟨t₃⟩ := (loop_triangle_iff 2 3 6).2 (by decide)
  obtain ⟨t₀⟩ := (loop_triangle_iff 3 5 15).2 (by decide)
  exact tetrahedral_commute_iff t₃ t₀

example : Nonempty (Edge.CompStruct (loop 6) (loop 5) (loop 30)) ∧
    Nonempty (Edge.CompStruct (loop 2) (loop 15) (loop 30)) :=
  ⟨(loop_triangle_iff 6 5 30).2 (by decide), (loop_triangle_iff 2 15 30).2 (by decide)⟩

-- Change only the long diagonal 30 to 31. Both remaining triangles fail,
-- so the coherence statement is an equivalence and not existence.
example : ¬ Nonempty (Edge.CompStruct (loop 6) (loop 5) (loop 31)) ∧
    ¬ Nonempty (Edge.CompStruct (loop 2) (loop 15) (loop 31)) :=
  ⟨fun h ↦ (by decide : 5 * 6 ≠ (31 : ℕ)) ((loop_triangle_iff 6 5 31).1 h),
    fun h ↦ (by decide : 15 * 2 ≠ (31 : ℕ)) ((loop_triangle_iff 2 15 31).1 h)⟩

-- Distinct parallel loops are not related by an identity-leg triangle.
example : ¬ Nonempty (Edge.CompStruct
    (Edge.id (X := nerve LoopCat) (nerveEquiv.symm star)) (loop 2) (loop 3)) := by
  have h : loop 1 = Edge.id (X := nerve LoopCat) (nerveEquiv.symm star) :=
    nerve.edgeMk_id (C := LoopCat) star
  rw [← h]
  intro ht
  exact (by decide : 2 * 1 ≠ (3 : ℕ)) ((loop_triangle_iff 1 2 3).1 ht)

-- A moving nonidentity loop is reflexive in every prescribed variant.
example : Nonempty (Edge.CompStruct
      (Edge.id (X := nerve LoopCat) (nerveEquiv.symm star)) (loop 2) (loop 2)) ∧
    Nonempty (Edge.CompStruct (loop 2)
      (Edge.id (X := nerve LoopCat) (nerveEquiv.symm star)) (loop 2)) :=
  ⟨⟨Edge.CompStruct.idComp (loop 2)⟩, ⟨Edge.CompStruct.compId (loop 2)⟩⟩

namespace SkeletonFixture

open Opposite TetrahedralOneSkeleton

private abbrev EndNat := Function.End ℕ
private abbrev C := SingleObj EndNat
private abbrev o : C := SingleObj.star EndNat

private def a : EndNat := fun n ↦ 2 * n + 1
private def b : EndNat := fun n ↦ 3 * n + 1
private def c : EndNat := fun n ↦ 5 * n + 3

private def label (long : EndNat) (i j : Fin 4) : EndNat :=
  match i.val, j.val with
  | 0, 1 => a
  | 1, 2 => b
  | 2, 3 => c
  | 0, 2 => b * a
  | 1, 3 => c * b
  | 0, 3 => long
  | _, _ => 1

private lemma label_self (long : EndNat) (i : Fin 4) : label long i i = 1 := by
  fin_cases i <;> rfl

private def vertices {d : SimplexCategoryᵒᵖ} (s : (oneSkeleton : SSet.{0}).obj d) :
    Fin (d.unop.len + 1) →o Fin 4 :=
  (stdSimplex.objEquiv s.val).toOrderHom

-- A simplex in the one-skeleton factors through a vertex or an edge.
private theorem no_two_jumps {d : SimplexCategoryᵒᵖ} (s : (oneSkeleton : SSet.{0}).obj d)
    {i j k : Fin (d.unop.len + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    vertices s i = vertices s j ∨ vertices s j = vertices s k := by
  obtain ⟨s, hs⟩ := s
  change s ∈ (⨆ (m : Fin 2) (t : (Δ[3] : SSet.{0}).nonDegenerate m),
    Subcomplex.ofSimplex t.1).obj d at hs
  simp only [Subfunctor.iSup_obj, Set.iUnion_coe_set, Set.mem_iUnion,
    exists_prop, Subcomplex.mem_ofSimplex_obj_iff] at hs
  obtain ⟨⟨m, hm⟩, t, _, f, rfl⟩ := hs
  have h₁ := f.toOrderHom.monotone hij
  have h₂ := f.toOrderHom.monotone hjk
  have hk : (f.toOrderHom k).val < m + 1 := (f.toOrderHom k).isLt
  have hd : f.toOrderHom i = f.toOrderHom j ∨ f.toOrderHom j = f.toOrderHom k := by omega
  change (stdSimplex.objEquiv t).toOrderHom (f.toOrderHom i) =
    (stdSimplex.objEquiv t).toOrderHom (f.toOrderHom j) ∨
    (stdSimplex.objEquiv t).toOrderHom (f.toOrderHom j) =
      (stdSimplex.objEquiv t).toOrderHom (f.toOrderHom k)
  exact hd.imp (congrArg _) (congrArg _)

private def labelledChain (long : EndNat) {d : SimplexCategoryᵒᵖ}
    (s : (oneSkeleton : SSet.{0}).obj d) : ComposableArrows C d.unop.len where
  obj _ := o
  map {i j} _ := label long (vertices s i) (vertices s j)
  map_id i := label_self long (vertices s i)
  map_comp {i j k} f g := by
    change label long (vertices s i) (vertices s k) =
      label long (vertices s j) (vertices s k) * label long (vertices s i) (vertices s j)
    obtain h | h := no_two_jumps s (leOfHom f) (leOfHom g)
    · simp [h, label_self]
    · simp [h, label_self]

private def diagram (long : EndNat) : (oneSkeleton : SSet.{0}) ⟶ nerve C where
  app _ := ↾fun s ↦ labelledChain long s
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply ComposableArrows.ext (fun _ ↦ rfl)
    intro i hi
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem diagramEdge (long : EndNat) (i j : Fin 4) (h : i ≤ j) :
    (nerve.homEquiv ((edge i j h).map (diagram long)) : EndNat) = label long i j := by
  erw [nerve.homEquiv_apply]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change label long (vertices (edge i j h).edge 0) (vertices (edge i j h).edge 1) = _
  simp only [vertices, edge_val]
  rfl

private theorem triangle_iff {x y z : (nerve C) _⦋0⦌}
    (f : (nerve C).Edge x y) (g : (nerve C).Edge y z) (h : (nerve C).Edge x z) :
    Nonempty (Edge.CompStruct f g h) ↔ nerve.homEquiv f ≫ nerve.homEquiv g = nerve.homEquiv h := by
  constructor
  · rintro ⟨w⟩
    exact nerve.homEquiv_comp w
  · intro w
    obtain ⟨x, rfl⟩ := (nerveEquiv (C := C)).symm.surjective x
    obtain ⟨y, rfl⟩ := (nerveEquiv (C := C)).symm.surjective y
    obtain ⟨z, rfl⟩ := (nerveEquiv (C := C)).symm.surjective z
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective h
    exact (nerve.nonempty_compStruct_iff f g h).mpr (by simpa only [nerve.homEquiv_edgeMk] using w)

private theorem fill_iff (long : EndNat) (i : Fin 4) :
    FaceFills (diagram long) i ↔
      label long (i.succAbove 1) (i.succAbove 2) * label long (i.succAbove 0) (i.succAbove 1) =
        label long (i.succAbove 0) (i.succAbove 2) := by
  rw [← faceFill_iff (diagram long) i, triangle_iff]
  simp only [SingleObj.comp_as_mul, diagramEdge]

private theorem outerFaces (long : EndNat) :
    FaceFills (diagram long) 0 ∧ FaceFills (diagram long) 3 :=
  ⟨(fill_iff long 0).mpr rfl, (fill_iff long 3).mpr rfl⟩

-- Both adjacent label pairs detect reversing the multiplication order.
example : (b * a) 0 ≠ (a * b) 0 ∧ (c * b) 0 ≠ (b * c) 0 := by decide

-- The same long diagonal of this actual one-skeleton fills both inner faces.
example : FaceFills (diagram (c * b * a)) 1 ∧ FaceFills (diagram (c * b * a)) 2 := by
  have outer := outerFaces (c * b * a)
  have h₁ := (fill_iff (c * b * a) 1).mpr (mul_assoc c b a).symm
  exact ⟨h₁, (commute_iff _ outer.1 outer.2).mp h₁⟩

-- Reverse the long composite, keeping every other edge fixed.
example : ¬ FaceFills (diagram (a * (c * b))) 1 ∧ ¬ FaceFills (diagram (a * (c * b))) 2 := by
  have outer := outerFaces (a * (c * b))
  have h₂ : ¬ FaceFills (diagram (a * (c * b))) 2 := by
    intro h
    exact (by decide : (23 : ℕ) ≠ 17) (congrFun ((fill_iff (a * (c * b)) 2).mp h) 0)
  exact ⟨fun h₁ ↦ h₂ ((commute_iff _ outer.1 outer.2).mp h₁), h₂⟩

end SkeletonFixture

#print axioms literalTriangle_extension_iff
#print axioms tetrahedral_commute_iff
#print axioms prescribedSourceIdentityHomotopy_equivalence
#print axioms prescribedIdentityHomotopy_relations
#print axioms prescribedIdentityHomotopy_all_equivalence

#print axioms TetrahedralOneSkeleton.vertex_val
#print axioms TetrahedralOneSkeleton.edge_val
#print axioms TetrahedralOneSkeleton.faceBoundary_ι
#print axioms TetrahedralOneSkeleton.faceBoundary_edge
#print axioms TetrahedralOneSkeleton.faceFill_iff
#print axioms TetrahedralOneSkeleton.commute_iff

end LeanFormalizations.Quasicategories.TetrahedralCoherenceTests
