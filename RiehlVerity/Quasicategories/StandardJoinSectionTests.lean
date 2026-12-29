module

import RiehlVerity.Quasicategories.StandardJoinSection

/-!
# Consumers for the two standard joins
-/

open CategoryTheory SSet
open scoped Simplicial

universe u
namespace LeanFormalizations.Quasicategories.StandardJoinSectionTests
open StandardJoinSection

/-- The comparison hits every parametrized simplex on the nose. -/
theorem onto (m n : ℕ) (T : SSet.{u}) :
    Function.Surjective (fun f : T ⟶ fatJoin Δ[m] Δ[n] ↦ f ≫ fatJoinComparison _ _) := by
  exact fun d ↦ ⟨d ≫ StandardJoinSection.split m n, by
    simp only [Category.assoc, split_comp, Category.comp_id]⟩

/-- Use the ordered-sum coordinates in both directions, including two points. -/
theorem points :
    (simplicialJoinStdIso.{u} 0 0).inv ≫ StandardJoinSection.split 0 0 ≫
      fatJoinComparison _ _ ≫ (simplicialJoinStdIso 0 0).hom = 𝟙 _ := by
  rw [← Category.assoc (StandardJoinSection.split _ _), split_comp, Category.id_comp,
    Iso.inv_hom_id]

theorem ends (m n : ℕ) :
    (simplicialJoinInl _ _ ≫ StandardJoinSection.split.{u} m n = fatJoinInl _ _) ∧
    (simplicialJoinInr _ _ ≫ StandardJoinSection.split.{u} m n = fatJoinInr _ _) ∧
    StandardJoinSection.split.{u} m n ≫ fatJoinProjection _ _ = simplicialJoinColor _ _ :=
  ⟨left m n, right m n, color m n⟩

/-- The diagonal of an interval cylinder retains both entire labels. -/
theorem diagonal (m n : ℕ) (x : ⦋1⦌ ⟶ ⦋m⦌) (y : ⦋1⦌ ⟶ ⦋n⦌) :
    degree.{u} m n 1 ((fatJoinCylinder Δ[m] Δ[n]).app _
      ((stdSimplex.objEquiv.symm x, stdSimplex.objEquiv.symm y),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      .inr (.inl (⟨𝟙 _, fun i ↦ ⟨i, rfl⟩⟩, x, y)) := by
  have h := degree_restrict.{u} m n (𝟙 _) x y (𝟙 _)
  have ht : Function.Surjective (𝟙 ⦋1⦌ ≫ 𝟙 _).toOrderHom := fun i ↦ ⟨i, rfl⟩
  rw [dite_eq_left ht] at h
  simpa only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply,
    Category.id_comp] using h

/-- Restricting the diagonal at the first vertex drops the second label. -/
theorem start (m n : ℕ) (x : ⦋1⦌ ⟶ ⦋m⦌) (y : ⦋1⦌ ⟶ ⦋n⦌) :
    degree.{u} m n 0 ((fatJoin Δ[m] Δ[n]).map (SimplexCategory.δ (1 : Fin 2)).op
      ((fatJoinCylinder _ _).app _ ((stdSimplex.objEquiv.symm x, stdSimplex.objEquiv.symm y),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) = .inl (SimplexCategory.δ 1 ≫ x) := by
  let a := SimplexCategory.δ (1 : Fin 2)
  have ht : ¬ Function.Surjective (a ≫ 𝟙 _).toOrderHom := by
    rintro h
    obtain ⟨i, hi⟩ := h 1
    fin_cases i
    exact (by decide : (0 : Fin 2) ≠ 1) hi
  have h := degree_restrict.{u} m n a x y (𝟙 _)
  rw [dite_eq_right ht, ite_eq_left (show (a ≫ 𝟙 _).toOrderHom 0 = 0 from rfl)] at h
  exact h

end LeanFormalizations.Quasicategories.StandardJoinSectionTests
