module

public import LeanFormalizations.Quasicategories.DiscreteDiagrams
public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Upper bounds in filtered nerves of posets

For the forward implication of HTT Example 5.3.1.8, apply filteredness to the
discrete diagram of a small subset. The cone vertex is an upper bound because
the cone has an edge from each diagram vertex to its new vertex.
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

/-- Every `κ`-small subset of a poset whose nerve is `κ`-filtered has a common
upper bound, as in the forward implication of HTT Example 5.3.1.8. -/
theorem exists_upperBound_of_isKappaFiltered_nerve {P : Type u} [PartialOrder P]
    {κ : Cardinal.{v}} (hP : IsKappaFiltered (nerve P) κ) (S : Set P) (hS : HasCardinalLT S κ) :
    ∃ b : P, ∀ a ∈ S, a ≤ b := by
  let K : SSet.{u} := (SimplicialObject.const (Type u)).obj S
  let e := constHomEquiv (↥S) (nerve P)
  let vertices : S → (nerve P) _⦋0⦌ := fun a ↦ ComposableArrows.mk₀ a.val
  let f : K ⟶ nerve P := e.symm vertices
  obtain ⟨g, hg⟩ := hP.extend ((isKappaSmall_const_iff (↥S) κ).2 hS) f
  let apex := SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ g)
  refine ⟨apex.obj 0, ?_⟩
  intro a ha
  let z : S := ⟨a, ha⟩
  let p : (Δ[0] : SSet.{u}) ⟶ K := SSet.const z
  let j := simplicialJoinBifunctor.map (p ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let edge : (Δ[1] : SSet.{u}) ⟶ nerve P := (simplicialJoinStdIso 0 0).inv ≫ j ≫ g
  let α := SSet.yonedaEquiv edge
  have hLeft : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ edge = p ≫ f := by
    calc
      _ = (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
          (simplicialJoinStdIso 0 0).inv) ≫ j ≫ g := by simp [edge]
      _ = (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ j) ≫ g := by
        rw [joinPoint_left, Category.assoc]
      _ = p ≫ f := by rw [simplicialJoinInl_naturality, Category.assoc, hg]
  have hRight : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ edge =
      simplicialJoinInr K Δ[0] ≫ g := by
    calc
      _ = (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫
          (simplicialJoinStdIso 0 0).inv) ≫ j ≫ g := by simp [edge]
      _ = (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ j) ≫ g := by
        rw [joinPoint_right, Category.assoc]
      _ = _ := by rw [simplicialJoinInr_naturality, Category.id_comp]
  have hSource : α.obj 0 = a := by
    change ((nerve P).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SSet.yonedaEquiv edge)).obj 0 = a
    rw [SSet.yonedaEquiv_naturality, hLeft, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    change (e f z).obj 0 = a
    rw [show e f = vertices from e.apply_symm_apply vertices]
    rfl
  have hTarget : α.obj 1 = apex.obj 0 := by
    change ((nerve P).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (SSet.yonedaEquiv edge)).obj 0 = _
    rw [SSet.yonedaEquiv_naturality, hRight]
  rw [← hSource, ← hTarget]
  exact leOfHom (α.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

example : ∃ b : ULift.{u} (Fin 2), ∀ a : ULift.{u} (Fin 2), a ≤ b := by
  have h := (isKappaFiltered_iff_of_iso (SSet.stdSimplex.isoNerve.{u} 1) Cardinal.aleph0.{u}).1
    (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  obtain ⟨b, hb⟩ := exists_upperBound_of_isKappaFiltered_nerve h Set.univ
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact ⟨b, fun a ↦ hb a (Set.mem_univ a)⟩

end LeanFormalizations.Quasicategories
