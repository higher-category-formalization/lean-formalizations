module

public import LeanFormalizations.Quasicategories.SimplicialJoin

/-!
# The diagonal in the standard-simplex join presentations

Joining a point with the target of an edge gives the same inclusion of the extreme
vertices in a triangle as joining the source of an edge with a point. These are the
two descriptions of the common diagonal of the square in Cnossen, *Stable Homotopy
Theory and Higher Algebra*, Convention 1.7.15 and Definition 1.7.16.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

private theorem stdSimplexOne_hom_ext {n : ℕ} {f g : (Δ[1] : SSet.{u}) ⟶ Δ[n]}
    (h₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ f = SSet.stdSimplex.δ (1 : Fin 2) ≫ g)
    (h₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ f = SSet.stdSimplex.δ (0 : Fin 2) ≫ g) :
    f = g := by
  let a := SSet.stdSimplex.preimage f
  let b := SSet.stdSimplex.preimage g
  have ha : SSet.stdSimplex.map a = f := SSet.stdSimplex.map_preimage f
  have hb : SSet.stdSimplex.map b = g := SSet.stdSimplex.map_preimage g
  have equal₀ : SimplexCategory.δ (1 : Fin 2) ≫ a = SimplexCategory.δ (1 : Fin 2) ≫ b :=
    SSet.stdSimplex.{u}.map_injective (by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ha, hb]
      exact h₀)
  have equal₁ : SimplexCategory.δ (0 : Fin 2) ≫ a = SimplexCategory.δ (0 : Fin 2) ≫ b :=
    SSet.stdSimplex.{u}.map_injective (by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ha, hb]
      exact h₁)
  have equal : a = b := SimplexCategory.Hom.ext_one_left a b
    (congrArg (fun v : ⦋0⦌ ⟶ ⦋n⦌ ↦ v.toOrderHom 0) equal₀)
    (congrArg (fun v : ⦋0⦌ ⟶ ⦋n⦌ ↦ v.toOrderHom 0) equal₁)
  rw [← ha, ← hb, equal]

private theorem joinPoints_hom_ext {n : ℕ}
    {f g : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[n]}
    (h₀ : simplicialJoinInl Δ[0] Δ[0] ≫ f = simplicialJoinInl Δ[0] Δ[0] ≫ g)
    (h₁ : simplicialJoinInr Δ[0] Δ[0] ≫ f = simplicialJoinInr Δ[0] Δ[0] ≫ g) :
    f = g := by
  let e := simplicialJoinStdIso.{u} 0 0
  have left : SSet.stdSimplex.δ (1 : Fin 2) ≫ e.inv = simplicialJoinInl Δ[0] Δ[0] := by
    have vertex : simplicialJoinInl Δ[0] Δ[0] ≫ e.hom = SSet.stdSimplex.δ (1 : Fin 2) := by
      rw [simplicialJoinStdIso_inl]
      congr 1
      ext i
      fin_cases i
      rfl
    rw [← vertex, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have right : SSet.stdSimplex.δ (0 : Fin 2) ≫ e.inv = simplicialJoinInr Δ[0] Δ[0] := by
    have vertex : simplicialJoinInr Δ[0] Δ[0] ≫ e.hom = SSet.stdSimplex.δ (0 : Fin 2) := by
      rw [simplicialJoinStdIso_inr]
      congr 1
      ext i
      fin_cases i
      rfl
    rw [← vertex, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_epi e.inv).1
  apply stdSimplexOne_hom_ext
  · simpa only [← Category.assoc, left] using h₀
  · simpa only [← Category.assoc, right] using h₁

/-- Joining a point on the left of the target inclusion gives the diagonal. -/
theorem simplicialJoinPoint_target_diagonal :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
  apply joinPoints_hom_ext
  · simp only [← Category.assoc, simplicialJoinInl_naturality, simplicialJoinStdIso_inl]
    simp only [simplicialJoinStdIso_inl, Category.id_comp]
    change SSet.stdSimplex.{u}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    decide
  · simp only [← Category.assoc, simplicialJoinInr_naturality, simplicialJoinStdIso_inr]
    simp only [Category.assoc, simplicialJoinStdIso_inr]
    change SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2)) ≫
        SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    decide

/-- Joining a point on the right of the source inclusion gives the diagonal. -/
theorem simplicialJoinSource_point_diagonal :
    simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
  apply joinPoints_hom_ext
  · simp only [← Category.assoc, simplicialJoinInl_naturality, simplicialJoinStdIso_inl]
    simp only [Category.assoc, simplicialJoinStdIso_inl]
    change SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2)) ≫
        SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    decide
  · simp only [← Category.assoc, simplicialJoinInr_naturality, simplicialJoinStdIso_inr]
    simp only [simplicialJoinStdIso_inr, Category.id_comp]
    change SSet.stdSimplex.{u}.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫
        SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    decide

end LeanFormalizations.Quasicategories
