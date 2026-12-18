module

public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

import all LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration

/-!
# Cancelling the initial edge of a joined triangle

A vertex of the right factor and the two vertices of the prefixed edge form
an actual triangle. In the proof of HTT Lemma 2.4.6.2 the initial edge and
the long edge are equivalences, so the edge from the second vertex to the
chosen right vertex is an equivalence as well.
-/

public section

open CategoryTheory SSet AugmentedSimplexCategory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem joinTriangle_leftCoface (i : Fin 2) :
    stdSimplex.δ i.castSucc ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  have hi : tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) = SimplexCategory.δ i.castSucc := by
    fin_cases i <;> decide
  have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id, hi] at hn
  change simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 1 0).hom = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc at hn
  apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hn,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem joinTriangle_lastCoface :
    stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
  exact congrArg stdSimplex.map (by decide : SimplexCategory.δ (2 : Fin 3) = inl' ⦋1⦌ ⦋0⦌)

/-- If the prefixed edge and the edge from vertex `0` to a chosen right vertex
are equivalences, the edge from vertex `1` to that same right vertex is an
equivalence. The two joined edges use the specified vertex map `v`. -/
theorem nonempty_invStruct_join_secondEndpoint {K X : SSet.{u}} [X.Quasicategory]
    (v : (Δ[0] : SSet.{u}) ⟶ K) (b : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ X)
    (hInitial : Nonempty (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ b))).InvStruct)
    (hLong : Nonempty (Edge.mk' (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ v) ≫ b))).InvStruct) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ v) ≫ b))).InvStruct := by
  let t := (simplicialJoinStdIso.{u} 1 0).inv ≫ simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ v) ≫ b
  have hleft (i : Fin 2) : stdSimplex.δ i.castSucc ≫ t = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ v) ≫ b := by
    dsimp only [t]
    rw [← Category.assoc (stdSimplex.δ i.castSucc), joinTriangle_leftCoface,
      Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 Δ[0])),
      ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  have hlast : stdSimplex.δ (2 : Fin 3) ≫ t = simplicialJoinInl Δ[1] K ≫ b := by
    dsimp only [t]
    rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), joinTriangle_lastCoface,
      ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  obtain ⟨_, _, _, e₀₁, e₁₂, e₀₂, triangle, htriangle⟩ :=
    Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv t)
  have he₀₁ : e₀₁.edge = SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ b) := by
    rw [← triangle.d₂, htriangle, ← stdSimplex.yonedaEquiv_δ_comp, hlast]
  have he₀₂ : e₀₂.edge = SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ v) ≫ b) := by
    rw [← triangle.d₁, htriangle, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv (hleft 1)
  have he₁₂ : e₁₂.edge = SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ v) ≫ b) := by
    rw [← triangle.d₀, htriangle, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv (hleft 0)
  obtain ⟨I⟩ := triangle.invStruct_twoOutOfThree.2.1
    ⟨hInitial.some.ofEq he₀₁.symm⟩ ⟨hLong.some.ofEq he₀₂.symm⟩
  exact ⟨I.ofEq he₁₂⟩

end LeanFormalizations.Quasicategories
