module

public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
public import LeanFormalizations.Quasicategories.StandardBoundaryHornJoin
public import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# The inner horn from a simplex with two prefixed vertices

Joining `Δ[1]` with the boundary of the right simplex and adjoining the full
face at the second endpoint gives the inner horn at vertex `1`. This gives the
final gluing and filling step in the proof of HTT Lemma 2.4.6.2.
-/

public section

open CategoryTheory Limits SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Two maps, one on the face opposite vertex `0` and one on the join with the
right boundary, extend to the full join when they agree on the joined boundary
of that face. The restrictions of the extension are the prescribed maps. -/
theorem exists_extension_prefixedBoundaryInnerHorn (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : simplicialJoin (Δ[0] : SSet.{u}) Δ[n + 1] ⟶ X)
    (b : simplicialJoin (Δ[1] : SSet.{u}) ∂Δ[n + 1] ⟶ X)
    (h : simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (boundary (n + 1)).ι) ≫ a =
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (∂Δ[n + 1] : SSet.{u})) ≫ b) :
    ∃ f : simplicialJoin (Δ[1] : SSet.{u}) Δ[n + 1] ⟶ X,
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[n + 1]) ≫ f = a ∧
      simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ (boundary (n + 1)).ι) ≫ f = b := by
  let e := standardBoundaryHornJoinIso.{u} 0 n
  let po := simplicialJoin_isPushout_comp_iso (stdSimplex.δ (0 : Fin 2)) (boundary (n + 1)).ι e
    (prefixedBoundaryInnerHorn_range_sup n)
  let d := po.desc a b h
  obtain ⟨fill, hfill⟩ := Quasicategory.hornFilling (S := X)
    (n := 0 + n + 3) (i := 1) (by simp) (by change 1 < 0 + n + 3; omega) d
  refine ⟨e.hom ≫ fill, ?_, ?_⟩
  · rw [← Category.assoc, ← Subcomplex.lift_ι
      (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[n + 1]) ≫ e.hom)
      (prefixedBoundaryInnerHorn_range_sup n ▸ le_sup_left), Category.assoc, ← hfill]
    exact po.inl_desc a b h
  · rw [← Category.assoc, ← Subcomplex.lift_ι
      (simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ (boundary (n + 1)).ι) ≫ e.hom)
      (prefixedBoundaryInnerHorn_range_sup n ▸ le_sup_right), Category.assoc, ← hfill]
    exact po.inr_desc a b h

end LeanFormalizations.Quasicategories
