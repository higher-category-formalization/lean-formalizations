module

public import LeanFormalizations.Quasicategories.ConeFibersPushouts
public import Mathlib.AlgebraicTopology.Quasicategory.Basic

import LeanFormalizations.Quasicategories.IteratedOvercategory
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Cone vertices over the first and long edges of a triangle

Over a quasicategory, a cone vertex over either of these edges extends
to a cone vertex over the full triangle. An inner two-horn gives the new
face, and an inner three-horn extends the resulting diagram. The
standard-simplex join identifications give the actual restriction maps.

These vertex-surjectivity statements supply the cone extension step in
the Cartesian triangle comparison under the quasicategory hypothesis.
[HTT Proposition 2.4.1.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L113-L132)
-/

public section

open CategoryTheory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

namespace LeanFormalizations.Quasicategories

universe u

private theorem triangle_with_given_spine {C : SSet.{u}} [C.Quasicategory]
    (a b : (Δ[1] : SSet.{u}) ⟶ C)
    (h : stdSimplex.δ (0 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b) :
    ∃ c : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (2 : Fin 3) ≫ c = a ∧ stdSimplex.δ (0 : Fin 3) ≫ c = b := by
  obtain ⟨t, ha, hb⟩ := horn₂₁.isPushout.exists_desc a b h
  obtain ⟨c, hc⟩ := Quasicategory.hornFilling
    (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < Fin.last 2 by decide) t
  refine ⟨c, ?_, ?_⟩
  · rw [← horn.ι_ι_assoc (1 : Fin 3) 2 (by decide), ← hc]
    exact ha
  · rw [← horn.ι_ι_assoc (1 : Fin 3) 0 (by decide), ← hc]
    exact hb

private theorem join_zero_two_faces {C : SSet.{u}} [C.Quasicategory]
    (σ c : (Δ[2] : SSet.{u}) ⟶ C)
    (h : stdSimplex.δ (1 : Fin 3) ≫ σ = stdSimplex.δ (0 : Fin 3) ≫ c) :
    ∃ t : (Δ[3] : SSet.{u}) ⟶ C,
      stdSimplex.δ (0 : Fin 4) ≫ t = σ ∧ stdSimplex.δ (2 : Fin 4) ≫ t = c := by
  have shared : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ c =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ := by
    calc
      _ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ c := by
        have e : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by decide
        simpa only [Functor.map_comp, Category.assoc, CosimplicialObject.δ] using
          congrArg (fun f ↦ stdSimplex.map f ≫ c) e
      _ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ := by rw [h]
      _ = _ := by
        have e : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by decide
        simpa only [Functor.map_comp, Category.assoc, CosimplicialObject.δ] using
          congrArg (fun f ↦ stdSimplex.map f ≫ σ) e
  obtain ⟨f₃, h₃₂, h₃₀⟩ := triangle_with_given_spine _ _ shared
  obtain ⟨f, h₀, h₂, _⟩ := horn₃₁.exists_desc σ c f₃ h₃₀.symm h h₃₂.symm
  obtain ⟨t, ht⟩ := Quasicategory.hornFilling
    (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < Fin.last 3 by decide) f
  refine ⟨t, ?_, ?_⟩
  · rw [← horn.ι_ι_assoc (1 : Fin 4) 0 (by decide), ← ht]
    exact h₀
  · rw [← horn.ι_ι_assoc (1 : Fin 4) 2 (by decide), ← ht]
    exact h₂

private theorem join_zero_three_faces {C : SSet.{u}} [C.Quasicategory]
    (σ c : (Δ[2] : SSet.{u}) ⟶ C)
    (h : stdSimplex.δ (2 : Fin 3) ≫ σ = stdSimplex.δ (0 : Fin 3) ≫ c) :
    ∃ t : (Δ[3] : SSet.{u}) ⟶ C,
      stdSimplex.δ (0 : Fin 4) ≫ t = σ ∧ stdSimplex.δ (3 : Fin 4) ≫ t = c := by
  have shared : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ c =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σ := by
    calc
      _ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ c := by
        have e : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by decide
        simpa only [Functor.map_comp, Category.assoc, CosimplicialObject.δ] using
          congrArg (fun f ↦ stdSimplex.map f ≫ c) e
      _ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ := by rw [h]
      _ = _ := by
        have e : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by decide
        simpa only [Functor.map_comp, Category.assoc, CosimplicialObject.δ] using
          congrArg (fun f ↦ stdSimplex.map f ≫ σ) e
  obtain ⟨f₁, h₁₂, h₁₀⟩ := triangle_with_given_spine _ _ shared
  obtain ⟨f, h₀, _, h₃⟩ := horn₃₂.exists_desc σ f₁ c h₁₂ h h₁₀.symm
  obtain ⟨t, ht⟩ := Quasicategory.hornFilling
    (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < Fin.last 3 by decide) f
  refine ⟨t, ?_, ?_⟩
  · rw [← horn.ι_ι_assoc (2 : Fin 4) 0 (by decide), ← ht]
    exact h₀
  · rw [← horn.ι_ι_assoc (2 : Fin 4) 3 (by decide), ← ht]
    exact h₃

open AugmentedSimplexCategory

private theorem join_point_edge_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
      stdSimplex.δ (0 : Fin 3) := by
  rw [simplicialJoinStdIso_inr]
  exact congrArg stdSimplex.map (by decide : inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ 0)

private theorem join_point_triangle_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[2] ≫ (simplicialJoinStdIso 0 2).hom =
      stdSimplex.δ (0 : Fin 4) := by
  rw [simplicialJoinStdIso_inr]
  exact congrArg stdSimplex.map (by decide : inr' ⦋0⦌ ⦋2⦌ = SimplexCategory.δ 0)

private theorem join_point_face (i : Fin 3) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
        (simplicialJoinStdIso 0 2).hom =
      (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.δ i.succ := by
  have eq : tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
    fin_cases i <;> decide
  have natural := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  have id_map : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.map_id _
  rw [id_map, eq] at natural
  exact natural

private theorem surjective_triangle_restrict_of_fill {C : SSet.{u}}
    (σ : (Δ[2] : SSet.{u}) ⟶ C) (i : Fin 3)
    (fill : ∀ c : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ i ≫ σ = stdSimplex.δ (0 : Fin 3) ≫ c →
        ∃ t : (Δ[3] : SSet.{u}) ⟶ C,
          stdSimplex.δ (0 : Fin 4) ≫ t = σ ∧ stdSimplex.δ i.succ ≫ t = c) :
    Function.Surjective ((leftJoinExtensionsRestrictTo (stdSimplex.δ i)
      (rfl : stdSimplex.δ i ≫ σ = stdSimplex.δ i ≫ σ)).app (op ⦋0⦌)) := by
  intro vertex
  let e₁ := simplicialJoinStdIso.{u} 0 1
  let e₂ := simplicialJoinStdIso.{u} 0 2
  let c := e₁.inv ≫ overcategoryConeDiagram (stdSimplex.δ i ≫ σ) vertex
  have hc : stdSimplex.δ (0 : Fin 3) ≫ c = stdSimplex.δ i ≫ σ := by
    dsimp only [c, e₁]
    rw [← join_point_edge_inr, Category.assoc, Iso.hom_inv_id_assoc]
    exact simplicialJoinInr_overcategoryConeDiagram _ _
  obtain ⟨t, ht₀, ht⟩ := fill c hc.symm
  let v : (leftJoinExtensions σ) _⦋0⦌ :=
    Under.homMk (e₂.hom ≫ t) (by
      change simplicialJoinInr (Δ[0] : SSet.{u}) Δ[2] ≫ e₂.hom ≫ t = σ
      dsimp only [e₂]
      rw [← Category.assoc, join_point_triangle_inr, ht₀])
  refine ⟨v, ?_⟩
  apply Under.UnderMorphism.ext
  rw [leftJoinExtensionsRestrictTo_app_right]
  rw [show v.right = e₂.hom ≫ t from rfl,
    ← overcategoryConeDiagram_eq_right (stdSimplex.δ i ≫ σ) vertex]
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) ≫
    (e₂.hom ≫ t) = overcategoryConeDiagram _ vertex
  rw [← Category.assoc, join_point_face, Category.assoc, ht]
  dsimp only [c, e₁]
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Every cone vertex over the long edge of a triangle in a quasicategory
extends to an actual cone vertex over the triangle. -/
theorem surjective_vertices_triangle_overcategory_restrict_long {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[2] : SSet.{u}) ⟶ C) :
    Function.Surjective ((leftJoinExtensionsRestrictTo (stdSimplex.δ (1 : Fin 3))
      (rfl : stdSimplex.δ (1 : Fin 3) ≫ σ = stdSimplex.δ (1 : Fin 3) ≫ σ)).app (op ⦋0⦌)) :=
  surjective_triangle_restrict_of_fill σ 1 (join_zero_two_faces σ)

/-- Every cone vertex over the first edge of a triangle in a quasicategory
extends to an actual cone vertex over the triangle. -/
theorem surjective_vertices_triangle_overcategory_restrict_first {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[2] : SSet.{u}) ⟶ C) :
    Function.Surjective ((leftJoinExtensionsRestrictTo (stdSimplex.δ (2 : Fin 3))
      (rfl : stdSimplex.δ (2 : Fin 3) ≫ σ = stdSimplex.δ (2 : Fin 3) ≫ σ)).app (op ⦋0⦌)) :=
  surjective_triangle_restrict_of_fill σ 2 (join_zero_three_faces σ)

end LeanFormalizations.Quasicategories
