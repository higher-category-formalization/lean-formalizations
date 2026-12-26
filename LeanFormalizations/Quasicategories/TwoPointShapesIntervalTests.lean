module

import LeanFormalizations.Quasicategories.TwoPointShapesIntervals
import LeanFormalizations.Quasicategories.RightMappingWeightPushout
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! A nondegenerate 1-simplex in the actual right mapping space of `I¹`: the
universal interval map. Its two faces land on different edges of the collapsed
triangle. A degree-one evaluation of the defining pushout detects the difference. -/
open CategoryTheory Limits Opposite SSet AugmentedSimplexCategory
open LeanFormalizations.Quasicategories TwoPoint RightMappingWeightPushout
open scoped Simplicial
namespace LeanFormalizations.Quasicategories.TwoPointIntervalTests
noncomputable section
set_option backward.isDefEq.respectTransparency false
private abbrev atEdges := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋1⦌)
private abbrev Q := stdSimplex.{0} ⋙ atEdges
private abbrev isoQ : stdSimplex.{0} ⋙ atEdges ≅ Q := Iso.refl _
private abbrev seed : Q.obj ⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
private def tag : Q.obj ⦋2⦌ ⟶ Bool := ↾fun (z : (Δ[2] : SSet.{0}) _⦋1⦌) ↦ if z 1 = 2 then decide (z 0 = 1) else false
private abbrev blank : Q.obj ⦋0⦌ ⟶ Bool := ↾fun _ ↦ false
private theorem matching : Q.map (inl' ⦋1⦌ ⦋0⦌) ≫ tag = Q.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ blank := by
  apply ConcreteCategory.hom_ext; intro z
  have h (i : Fin 2) : (inl' ⦋1⦌ ⦋0⦌).toOrderHom i ≠ 2 := by fin_cases i <;> decide
  exact ite_eq_right (h ((show (Δ[1] : SSet.{0}) _⦋1⦌ from z) 1))
private def readTag := (isPushout isoQ 1).desc tag blank matching
private abbrev face (i : Fin 2) := intervals.{0}.map (SimplexCategory.δ i)
private theorem readFace (i : Fin 2) : coneLeg isoQ 0 ≫ atEdges.map (face i).right ≫ readTag =
    Q.map (tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌)) ≫ tag := by
  change coneLeg isoQ 0 ≫ atEdges.map (rightMappingWeight.map (SimplexCategory.δ i)) ≫ readTag = _
  rw [← Category.assoc, coneLeg_naturality, Category.assoc]
  exact congrArg (_ ≫ ·) ((isPushout isoQ 1).inl_desc tag blank matching)
private theorem faces_ne : face 0 ≠ face 1 := by
  intro h
  have E := congrArg (fun m ↦ coneLeg isoQ 0 ≫ atEdges.map (Under.Hom.right m) ≫ readTag) h
  rw [readFace, readFace] at E
  have h₀ : tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) = SimplexCategory.δ (0 : Fin 3) := by decide
  have h₁ : tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) = SimplexCategory.δ (1 : Fin 3) := by decide
  rw [h₀, h₁] at E
  have v := ConcreteCategory.congr_hom E seed
  have l : tag ((Q.map (SimplexCategory.δ (0 : Fin 3))) seed) = true := by decide
  have r : tag ((Q.map (SimplexCategory.δ (1 : Fin 3))) seed) = false := by decide
  change tag ((Q.map (SimplexCategory.δ (0 : Fin 3))) seed) = tag ((Q.map (SimplexCategory.δ (1 : Fin 3))) seed) at v
  rw [l, r] at v
  contradiction

private abbrev T := (Δ[1] : SSet.{0})
private abbrev x := SSet.yonedaEquiv (rightMappingConeSource T)
private abbrev y := SSet.yonedaEquiv (rightMappingConeTarget T)
private def generator : probe T ⟶ vertices x y := (homEquiv _ _).symm ⟨𝟙 _, by
  simp only [probe, vertices, src_mark, Category.comp_id, x, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply], by
  simp only [probe, vertices, tgt_mark, Category.comp_id, y, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
private abbrev universal := (probeEquiv T x y).symm generator
private theorem endpoints (i : Fin 2) :
    probeEquiv (Δ[0] : SSet.{0}) x y (stdSimplex.δ i ≫ universal) = face i ≫ generator := by
  rw [probeEquiv_pre, Equiv.apply_symm_apply]; rfl

-- If the simplex were a degeneracy of a vertex, both face maps would be equal.
example : stdSimplex.δ (0 : Fin 2) ≫ universal ≠ stdSimplex.δ 1 ≫ universal := by
  intro h
  have m := congrArg (probeEquiv (Δ[0] : SSet.{0}) x y) h
  rw [endpoints, endpoints] at m
  apply faces_ne; apply Under.UnderMorphism.ext
  have hh := congrArg Under.Hom.right m
  change (face 0).right ≫ 𝟙 _ = (face 1).right ≫ 𝟙 _ at hh
  simpa only [Category.comp_id] using hh

end
end LeanFormalizations.Quasicategories.TwoPointIntervalTests
