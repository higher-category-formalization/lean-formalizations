module

public import LeanFormalizations.Quasicategories.DiscreteDiagrams
public import LeanFormalizations.Quasicategories.FilteredDiagrams

/-!
# Common targets of vertex families in filtered quasicategories

Applying the right-cone extension in HTT Definition 5.3.1.7 to a discrete
diagram gives a common target for a small family of vertices. Restricting
to a single diagram vertex and the cone apex gives an actual directed
edge. This specializes to the upper bound in HTT Example 5.3.1.8.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace LeanFormalizations.Quasicategories

private theorem joinPoint_left :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  have h : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
    ext i
    fin_cases i
    decide
  rw [← h, ← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem joinPoint_right :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    ext i
    fin_cases i
    decide
  rw [← h, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Every family of vertices indexed by a type of cardinality less than `κ`
in a `κ`-filtered quasicategory has a common target with an edge from each
vertex. -/
theorem IsKappaFiltered.exists_commonTarget {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) {A : Type u} (hA : HasCardinalLT A κ) (vertices : A → C _⦋0⦌) :
    ∃ apex : C _⦋0⦌, ∀ a, Nonempty (C.Edge (vertices a) apex) := by
  let K : SSet.{u} := (SimplicialObject.const (Type u)).obj A
  let vertexFamilyEquiv := constHomEquiv A C
  let f : K ⟶ C := vertexFamilyEquiv.symm vertices
  obtain ⟨cone, restricts⟩ := hC.extend ((isKappaSmall_const_iff A κ).2 hA) f
  let apex := SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ cone)
  refine ⟨apex, fun a ↦ ?_⟩
  let point : (Δ[0] : SSet.{u}) ⟶ K := SSet.const a
  let joinMap := simplicialJoinBifunctor.map (point ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let edge : (Δ[1] : SSet.{u}) ⟶ C := (simplicialJoinStdIso 0 0).inv ≫ joinMap ≫ cone
  have source : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ edge = point ≫ f := by
    dsimp only [edge]
    rw [← Category.assoc, joinPoint_left, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, restricts]
  have target : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ edge =
      simplicialJoinInr K Δ[0] ≫ cone := by
    dsimp only [edge]
    rw [← Category.assoc, joinPoint_right, ← Category.assoc, simplicialJoinInr_naturality,
      Category.id_comp]
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv edge) ?_ ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ edge) =
      vertices a
    rw [SimplexCategory.δ_one_eq_const, source, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change vertexFamilyEquiv f a = vertices a
    rw [show vertexFamilyEquiv f = vertices from vertexFamilyEquiv.apply_symm_apply vertices]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ edge) = apex
    rw [SimplexCategory.δ_zero_eq_const, target]

end LeanFormalizations.Quasicategories
