module

public import LeanFormalizations.Quasicategories.SimplicialJoin

/-!
# Naturality of standard-simplex joins

For the join of HTT Definition 1.2.8.1, the comparison with the standard simplex
on the ordered sum respects both factors' simplex operators. The maps agree on
the two blocks, which jointly determine a map into a standard simplex.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

/-- A map from two joined standard simplices into a standard simplex is determined by
its restrictions to the two factors. -/
theorem simplicialJoinStd_hom_ext {p q r : ℕ}
    {f g : simplicialJoin (Δ[p] : SSet.{u}) Δ[q] ⟶ Δ[r]}
    (hl : simplicialJoinInl Δ[p] Δ[q] ≫ f = simplicialJoinInl Δ[p] Δ[q] ≫ g)
    (hr : simplicialJoinInr Δ[p] Δ[q] ≫ f = simplicialJoinInr Δ[p] Δ[q] ≫ g) :
    f = g := by
  let e := simplicialJoinStdIso.{u} p q
  let a := SSet.stdSimplex.preimage (e.inv ≫ f)
  let b := SSet.stdSimplex.preimage (e.inv ≫ g)
  have hA : SSet.stdSimplex.map a = e.inv ≫ f := SSet.stdSimplex.map_preimage _
  have hB : SSet.stdSimplex.map b = e.inv ≫ g := SSet.stdSimplex.map_preimage _
  have left : SSet.stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ e.inv = simplicialJoinInl Δ[p] Δ[q] := by
    rw [← simplicialJoinStdIso_inl, Category.assoc, e.hom_inv_id, Category.comp_id]
  have right : SSet.stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ e.inv = simplicialJoinInr Δ[p] Δ[q] := by
    rw [← simplicialJoinStdIso_inr, Category.assoc, e.hom_inv_id, Category.comp_id]
  have h₁ : inl' ⦋p⦌ ⦋q⦌ ≫ a = inl' ⦋p⦌ ⦋q⦌ ≫ b := by
    apply SSet.stdSimplex.{u}.map_injective
    simpa only [CategoryTheory.Functor.map_comp, hA, hB, ← Category.assoc, left] using hl
  have h₂ : inr' ⦋p⦌ ⦋q⦌ ≫ a = inr' ⦋p⦌ ⦋q⦌ ≫ b := by
    apply SSet.stdSimplex.{u}.map_injective
    simpa only [CategoryTheory.Functor.map_comp, hA, hB, ← Category.assoc, right] using hr
  have h : a = b :=
    tensorObj_hom_ext (x := .of ⦋p⦌) (y := .of ⦋q⦌) (z := .of ⦋r⦌) a b h₁ h₂
  apply (cancel_epi e.inv).1
  rw [← hA, ← hB, h]

/-- The standard-simplex join comparison is natural in both simplex-category variables. -/
theorem simplicialJoinStdIso_naturality {p p' q q' : ℕ} (f : ⦋p⦌ ⟶ ⦋p'⦌) (g : ⦋q⦌ ⟶ ⦋q'⦌) :
    simplicialJoinBifunctor.map (SSet.stdSimplex.{u}.map f ×ₘ SSet.stdSimplex.map g) ≫
        (simplicialJoinStdIso p' q').hom =
      (simplicialJoinStdIso p q).hom ≫ SSet.stdSimplex.map (tensorHomOf f g) := by
  apply simplicialJoinStd_hom_ext
  · simp only [← Category.assoc, simplicialJoinInl_naturality, simplicialJoinStdIso_inl]
    rw [Category.assoc, simplicialJoinStdIso_inl,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg SSet.stdSimplex.map
      (inl_comp_tensorHom (x₁ := .of ⦋p⦌) (y₁ := .of ⦋p'⦌)
        (x₂ := .of ⦋q⦌) (y₂ := .of ⦋q'⦌) f g).symm
  · simp only [← Category.assoc, simplicialJoinInr_naturality, simplicialJoinStdIso_inr]
    rw [Category.assoc, simplicialJoinStdIso_inr,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg SSet.stdSimplex.map
      (inr_comp_tensorHom (x₁ := .of ⦋p⦌) (y₁ := .of ⦋p'⦌)
        (x₂ := .of ⦋q⦌) (y₂ := .of ⦋q'⦌) f g).symm

example :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
  have h : tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ (1 : Fin 3) := by
    decide
  simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.δ, h] using
    simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))

example :
    simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
  have h : tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) = SimplexCategory.δ (1 : Fin 3) := by
    decide
  simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.δ, h] using
    simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)

example :
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (0 : Fin 4)) ≫
        (simplicialJoinStdIso 1 3).hom =
      (simplicialJoinStdIso 1 2).hom ≫ SSet.stdSimplex.δ (2 : Fin 6) := by
  have h : tensorHomOf (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 4)) = SimplexCategory.δ (2 : Fin 6) := by
    decide
  simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.δ, h] using
    simplicialJoinStdIso_naturality.{u} (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 4))

end LeanFormalizations.Quasicategories
