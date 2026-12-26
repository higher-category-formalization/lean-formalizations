module

public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# The three tetrahedra of a triangular prism

We use Joël Riou's [enumeration and filtration](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/ProdStdSimplexOne.lean#L36-L163)
and the [horn API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L160-L166)
by Joël Riou and Nick Ward (Mathlib, Apache-2.0). Consecutive tetrahedra meet on a triangular
face. Their two compatibility equations suffice even on the intersection
of the first and last tetrahedra. This gives the gluing used by the
δ prism of [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.TrianglePrism

open prodStdSimplex₁

noncomputable section

abbrev prism := (Δ[2] : SSet.{u}) ⊗ Δ[1]

/-- The tetrahedron with its vertical edge at vertex i. -/
@[expose] def cell (i : Fin 3) : (Δ[3] : SSet.{u}) ⟶ prism.{u} :=
  SSet.yonedaEquiv.symm (nonDegenerateEquiv (p := 2) i).val

theorem first_overlap :
    stdSimplex.δ 1 ≫ cell.{u} 0 = stdSimplex.δ 1 ≫ cell 1 := by
  rw [cell, cell, stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
  exact congrArg SSet.yonedaEquiv.symm ((δ_succ_nonDegenerateEquiv (p := 2) 0).trans
    (δ_castSucc_nonDegenerateEquiv (p := 2) 1).symm)

theorem second_overlap :
    stdSimplex.δ 2 ≫ cell.{u} 1 = stdSimplex.δ 2 ≫ cell 2 := by
  rw [cell, cell, stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
  exact congrArg SSet.yonedaEquiv.symm ((δ_succ_nonDegenerateEquiv (p := 2) 1).trans
    (δ_castSucc_nonDegenerateEquiv (p := 2) 2).symm)

private theorem cover {n : SimplexCategoryᵒᵖ} (z : prism.{u}.obj n) :
    ∃ (i : Fin 3) (x : (Δ[3] : SSet.{u}).obj n), (cell i).app n x = z := by
  have h : z ∈ (filtration (Fin.last 2)).obj n := by rw [filtration_last]; trivial
  simp only [filtration, Subfunctor.iSup_obj, Set.mem_iUnion] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i.val, ?_⟩
  change z ∈ (Subcomplex.range (cell i.val)).obj n
  rwa [cell, Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]

private def coord (i : Fin 3) (k : Fin 4) : Fin 3 × Fin 2 :=
  ((SimplexCategory.σ i).toOrderHom k, stdSimplex.objMk₁.{0} (n := 3) i.succ.castSucc k)

private theorem atVertex {n : ℕ} (i : Fin 3) (x : (Δ[3] : SSet.{u}) _⦋n⦌)
    (k : Fin (n + 1)) :
    (((cell i).app _ x).1 k, ((cell i).app _ x).2 k) = coord i (x k) := by
  rfl

variable {X : SSet.{u}} (t : Fin 3 → ((Δ[3] : SSet.{u}) ⟶ X))
  (h₁ : stdSimplex.δ 1 ≫ t 0 = stdSimplex.δ 1 ≫ t 1)
  (h₂ : stdSimplex.δ 2 ≫ t 1 = stdSimplex.δ 2 ≫ t 2)

private theorem same {n : ℕ} {i j : Fin 3} {x y : (Δ[3] : SSet.{u}) _⦋n⦌}
    (h : (cell i).app _ x = (cell j).app _ y) : x = y := by
  have hcoord : ∀ (i j : Fin 3) (a b : Fin 4), coord i a = coord j b → a = b := by decide
  exact stdSimplex.ext _ _ fun k ↦ hcoord i j _ _ (by rw [← atVertex, ← atVertex, h])

private theorem across {n : ℕ} {i j : Fin 3} {x : (Δ[3] : SSet.{u}) _⦋n⦌}
    (h : (cell i).app _ x = (cell j).app _ x) (d : Fin 4)
    (hd : ∀ k, coord i k = coord j k → (SimplexCategory.δ d).toOrderHom (coord i k).1 = k)
    {a b : Fin 3} (e : stdSimplex.δ d ≫ t a = stdSimplex.δ d ≫ t b) :
    (t a).app _ x = (t b).app _ x := by
  let y := ((cell i).app _ x).1
  have hy : (stdSimplex.δ d).app _ y = x := by
    apply stdSimplex.ext
    intro k
    exact hd (x k) (by rw [← atVertex, ← atVertex, h])
  rw [← hy]
  exact congrArg (fun f ↦ f.app _ y) e

include h₁ h₂ in
private theorem compatible {n : ℕ} {i j : Fin 3} {x y : (Δ[3] : SSet.{u}) _⦋n⦌}
    (h : (cell i).app _ x = (cell j).app _ y) : (t i).app _ x = (t j).app _ y := by
  obtain rfl := same h
  have ordered (a b : Fin 3) (hab : a ≤ b) (he : (cell a).app _ x = (cell b).app _ x) :
      (t a).app _ x = (t b).app _ x := by
    obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        a = b ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 0 ∧ b = 2 := by omega
    · rfl
    · exact across t he 1 (by decide) h₁
    · exact across t he 2 (by decide) h₂
    · exact (across t he 1 (by decide) h₁).trans (across t he 2 (by decide) h₂)
  rcases le_total i j with e | e
  · exact ordered i j e h
  · exact (ordered j i e h.symm).symm

/-- Restricting to the three tetrahedra detects equality on the whole prism. -/
theorem hom_ext {f g : prism ⟶ X} (h : ∀ i, cell i ≫ f = cell i ≫ g) : f = g := by
  ext n z
  obtain ⟨i, x, rfl⟩ := cover z
  exact congrArg (fun k ↦ k.app _ x) (h i)

include h₁ h₂ in
/-- Glue the three tetrahedra in order along 023 and then 013. -/
theorem glue : ∃! f : prism ⟶ X, ∀ i, cell i ≫ f = t i := by
  choose i x hx using @cover.{u}
  let val (n : SimplexCategoryᵒᵖ) (z : prism.{u}.obj n) :=
    (t (i z)).app n (x z)
  have eval (n : SimplexCategoryᵒᵖ) (j : Fin 3) (y : (Δ[3] : SSet.{u}).obj n) :
      val n ((cell j).app n y) = (t j).app n y :=
    compatible t h₁ h₂ (n := n.unop.len) (hx _)
  let f : prism ⟶ X :=
    { app := fun n ↦ TypeCat.ofHom (val n)
      naturality := by
        intro n m a
        ext z
        change val m (prism.map a z) = X.map a (val n z)
        obtain ⟨j, y, rfl⟩ := cover z
        rw [← (cell j).naturality_apply a y, eval, eval, (t j).naturality_apply] }
  have hf (j : Fin 3) : cell j ≫ f = t j := by
    ext n y
    exact eval _ j y
  exact ⟨f, hf, fun g hg ↦ hom_ext fun j ↦ (hg j).trans (hf j).symm⟩

open MonoidalClosed

variable {K A B : SSet.{u}}

private def transpose : (A ⊗ K ⟶ X) ≃ (A ⟶ (ihom K).obj X) where
  toFun f := curry ((β_ K A).hom ≫ f)
  invFun f := (β_ K A).inv ≫ uncurry f
  left_inv f := by simp only [uncurry_curry, Iso.inv_hom_id_assoc]
  right_inv f := by simp only [Iso.hom_inv_id_assoc, curry_uncurry]

private theorem transpose_pre (d : A ⟶ B) (f : B ⊗ K ⟶ X) :
    transpose (d ▷ K ≫ f) = d ≫ transpose f := by
  change curry ((β_ K A).hom ≫ d ▷ K ≫ f) = d ≫ curry ((β_ K B).hom ≫ f)
  rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

theorem family_ext {f g : prism ⊗ K ⟶ X}
    (h : ∀ i, cell i ▷ K ≫ f = cell i ▷ K ≫ g) : f = g := by
  apply transpose.injective
  apply hom_ext
  intro i
  rw [← transpose_pre, ← transpose_pre, h]

/-- A parameter may be any simplicial set, with no fibrancy condition. -/
theorem glue_family (a b c : (Δ[3] : SSet.{u}) ⊗ K ⟶ X)
    (hab : stdSimplex.δ 1 ▷ K ≫ a = stdSimplex.δ 1 ▷ K ≫ b)
    (hbc : stdSimplex.δ 2 ▷ K ≫ b = stdSimplex.δ 2 ▷ K ≫ c) :
    ∃ f : prism ⊗ K ⟶ X, cell 0 ▷ K ≫ f = a ∧ cell 1 ▷ K ≫ f = b ∧ cell 2 ▷ K ≫ f = c := by
  let v : Fin 3 → (Δ[3] ⟶ (ihom K).obj X) := ![transpose a, transpose b, transpose c]
  have h : stdSimplex.δ 1 ≫ v 0 = stdSimplex.δ 1 ≫ v 1 := by
    change _ ≫ transpose a = _ ≫ transpose b
    rw [← transpose_pre, ← transpose_pre, hab]
  have h' : stdSimplex.δ 2 ≫ v 1 = stdSimplex.δ 2 ≫ v 2 := by
    change _ ≫ transpose b = _ ≫ transpose c
    rw [← transpose_pre, ← transpose_pre, hbc]
  obtain ⟨f, hf, _⟩ := glue v h h'
  refine ⟨transpose.symm f, ?_, ?_, ?_⟩ <;> apply transpose.injective <;>
    rw [transpose_pre, Equiv.apply_symm_apply, hf] <;> rfl

open SimplicialSquareGluing

theorem top : stdSimplex.δ 0 ≫ cell.{u} 0 = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> decide

theorem bottom : stdSimplex.δ 3 ≫ cell.{u} 2 = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> decide

theorem side01 :
    stdSimplex.δ 3 ≫ cell.{u} 0 = triangle01 ≫ stdSimplex.δ 2 ▷ Δ[1] ∧
    stdSimplex.δ 3 ≫ cell.{u} 1 = triangle10 ≫ stdSimplex.δ 2 ▷ Δ[1] := by
  constructor <;> apply CartesianMonoidalCategory.hom_ext <;> decide

theorem side12 :
    stdSimplex.δ 0 ≫ cell.{u} 1 = triangle01 ≫ stdSimplex.δ 0 ▷ Δ[1] ∧
    stdSimplex.δ 0 ≫ cell.{u} 2 = triangle10 ≫ stdSimplex.δ 0 ▷ Δ[1] := by
  constructor <;> apply CartesianMonoidalCategory.hom_ext <;> decide

theorem side02 :
    stdSimplex.δ 2 ≫ cell.{u} 0 = triangle01 ≫ stdSimplex.δ 1 ▷ Δ[1] ∧
    stdSimplex.δ 1 ≫ cell.{u} 2 = triangle10 ≫ stdSimplex.δ 1 ▷ Δ[1] := by
  constructor <;> apply CartesianMonoidalCategory.hom_ext <;> decide

/-- Read a prescribed horn of a family on its three triangular faces. -/
theorem horn_iff (d : (Λ[3, 2] : SSet) ⟶ X) (a : Δ[3] ⊗ K ⟶ X) :
    (horn 3 2).ι ▷ K ≫ a = fst _ K ≫ d ↔
      stdSimplex.δ 3 ▷ K ≫ a = fst _ K ≫ horn₃₂.ι₃ ≫ d ∧
      stdSimplex.δ 0 ▷ K ≫ a = fst _ K ≫ horn₃₂.ι₀ ≫ d ∧
      stdSimplex.δ 1 ▷ K ≫ a = fst _ K ≫ horn₃₂.ι₁ ≫ d := by
  have test (j : Fin 4) (hj : j ≠ 2) :
      horn.ι 2 j hj ▷ K ≫ (horn 3 2).ι ▷ K ≫ a = horn.ι 2 j hj ▷ K ≫ fst _ K ≫ d ↔
      stdSimplex.δ j ▷ K ≫ a = fst _ K ≫ horn.ι 2 j hj ≫ d := by
    rw [← comp_whiskerRight_assoc, horn.ι_ι, whiskerRight_fst_assoc]
  constructor
  · intro h
    exact ⟨(test 3 (by decide)).mp (by rw [h]), (test 0 (by decide)).mp (by rw [h]),
      (test 1 (by decide)).mp (by rw [h])⟩
  · rintro ⟨h₃, h₀, h₁⟩
    apply transpose.injective
    apply horn.hom_ext'
    intro j hj
    rw [← transpose_pre, ← transpose_pre]
    apply congrArg transpose
    apply (test j hj).mpr
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 3 := by revert j; decide
    · exact h₀
    · exact h₁
    · exact h₃

end

end LeanFormalizations.Quasicategories.TrianglePrism
