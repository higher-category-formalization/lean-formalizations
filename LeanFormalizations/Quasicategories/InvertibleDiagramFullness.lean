module

public import LeanFormalizations.Quasicategories.EquivalenceCoreFactorization
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.InvertibleDiagramInternalHom
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms

/-!
# Invertible diagrams form a full subcomplex

Cisinski 3.5.7 describes `h(B, X)` as the full subcategory on the diagrams
that send every edge to an equivalence. The corresponding vertices are
given by the usual simplicial function-space vertex equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem transpose_functionSpaceVertexEquiv_evaluation {B X : SSet.{u}} (f : B ⟶ X)
    (a : (Δ[0] : SSet.{u}) _⦋0⦌) :
    internalHomTranspose (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv B X f)) ≫
      PointwiseIsomorphisms.evaluation Δ[0] X a = f := by
  have eval_uncurry (g : B ⟶ (ihom (Δ[0] : SSet.{u})).obj X) :
      g ≫ PointwiseIsomorphisms.evaluation Δ[0] X a =
        lift (SSet.const a) (𝟙 B) ≫ uncurry g := by
    simp only [PointwiseIsomorphisms.evaluation, uncurry_eq, ← Category.assoc,
      comp_lift, SSet.comp_const, lift_whiskerLeft, Category.id_comp, Category.comp_id]
  rw [eval_uncurry]
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Equiv.symm_apply_apply,
    internalHomTranspose, uncurry_curry, uncurry_natural_left, curry', rightUnitor_hom,
    whiskerLeft_fst_assoc, braiding_hom_fst_assoc, lift_snd_assoc, Category.id_comp]

/-- The vertex corresponding to a diagram belongs to `h(B,X)` precisely when the diagram
takes every edge to an isomorphism in the ordinary homotopy category. -/
theorem functionSpaceVertexEquiv_mem_invertibleDiagramIhom_iff {B X : SSet.{u}} [X.Quasicategory]
    (f : B ⟶ X) :
    functionSpaceVertexEquiv B X f ∈ (invertibleDiagramIhom B X).obj (op ⦋0⦌) ↔
      ∀ {v w : B _⦋0⦌} (e : B.Edge v w), IsIso (HomotopyCategory.homMk (e.map f)) := by
  rw [mem_invertibleDiagramIhom_iff_pointwise_range_le,
    ← range_le_equivalenceCore_iff_isIso_homMk]
  simp only [transpose_functionSpaceVertexEquiv_evaluation]
  exact ⟨fun h ↦ h (stdSimplex.obj₀Equiv.symm 0), fun h _ ↦ h⟩

/-- A simplex belongs to the full subcomplex `h(B,X)` exactly when every vertex does. -/
theorem mem_invertibleDiagramIhom_iff_vertices {B X : SSet.{u}} [X.Quasicategory]
    {n : SimplexCategory} (σ : ((ihom B).obj X).obj (op n)) :
    σ ∈ (invertibleDiagramIhom B X).obj (op n) ↔
      ∀ v : ⦋0⦌ ⟶ n,
        ((ihom B).obj X).map v.op σ ∈ (invertibleDiagramIhom B X).obj (op ⦋0⦌) := by
  constructor
  · intro h v
    exact (invertibleDiagramIhom B X).map v.op h
  · intro h
    apply (mem_invertibleDiagramIhom_iff_pointwise_range_le σ).mpr
    intro a
    let v : ⦋0⦌ ⟶ n := stdSimplex.objEquiv a
    let origin : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
    have ha : (SSet.stdSimplex.map v).app (op ⦋0⦌) origin = a := by
      rw [← stdSimplex.objEquiv_symm_comp (𝟙 ⦋0⦌) v, Category.id_comp]
      exact stdSimplex.objEquiv.symm_apply_apply a
    have hv := (mem_invertibleDiagramIhom_iff_pointwise_range_le _).mp (h v) origin
    rwa [← SSet.yonedaEquiv_symm_naturality_left v σ, internalHomTranspose_restrict,
      Category.assoc, PointwiseIsomorphisms.evaluation_precomposition, ha] at hv

/-- The actual `h(B,X)` is the full subcomplex on diagrams that carry every edge
of `B` to an equivalence of `X`. -/
theorem mem_invertibleDiagramIhom_iff_vertices_map_edges {B X : SSet.{u}} [X.Quasicategory]
    {n : SimplexCategory} (σ : ((ihom B).obj X).obj (op n)) :
    σ ∈ (invertibleDiagramIhom B X).obj (op n) ↔
      ∀ (v : ⦋0⦌ ⟶ n) {b c : B _⦋0⦌} (e : B.Edge b c),
        IsIso (HomotopyCategory.homMk (e.map
          ((functionSpaceVertexEquiv B X).symm (((ihom B).obj X).map v.op σ)))) := by
  rw [mem_invertibleDiagramIhom_iff_vertices]
  apply forall_congr'
  intro v
  simpa only [Equiv.apply_symm_apply] using
    (functionSpaceVertexEquiv_mem_invertibleDiagramIhom_iff
      ((functionSpaceVertexEquiv B X).symm (((ihom B).obj X).map v.op σ)))

end LeanFormalizations.Quasicategories
