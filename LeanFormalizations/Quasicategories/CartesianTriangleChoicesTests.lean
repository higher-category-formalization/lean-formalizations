module

import LeanFormalizations.Quasicategories.CartesianTriangleChoices
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import LeanFormalizations.Quasicategories.FinalObjects
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-! Two different fillers over the same nondegenerate base triangle. The labels on
all edges of a simplicial set are represented by a right adjoint to evaluation. We
can change the label of the missing face without changing either prescribed one. -/
open CategoryTheory Limits MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories CartesianTriangle
open scoped Simplicial MonoidalCategory
namespace LeanFormalizations.Quasicategories.CartesianTriangleTests
noncomputable section
set_option backward.isDefEq.respectTransparency false
private abbrev D := (Δ[2] : SSet.{0})
private abbrev E := (Δ[1] : SSet.{0})
private abbrev d := op ⦋1⦌
private abbrev colors : SSet.{0} := (evaluationRightAdjoint (Type 0) d).obj Bool
private abbrev col {T : SSet.{0}} := (evaluationAdjunctionLeft (Type 0) d).homEquiv T Bool
private theorem pre {T U : SSet.{0}} (i : T ⟶ U) (l : U.obj d ⟶ Bool) :
    i ≫ col l = col (i.app d ≫ l) := ((evaluationAdjunctionLeft (Type 0) d).homEquiv_naturality_left i l).symm
private abbrev space := colors ⊗ D
private abbrev proj : space ⟶ D := snd _ _
private theorem allLift : (monomorphisms SSet.{0}).rlp proj := by
  intro A B i hi
  let _ : Mono i := hi
  constructor
  intro a b sq
  let l := col.symm (a ≫ fst ..)
  let L : B.obj d ⟶ Bool := ↾(Function.extend (i.app d) l (fun _ ↦ false))
  have hl : i.app d ≫ L = l := by
    apply ConcreteCategory.hom_ext; intro x
    exact (injective_of_mono (i.app d)).extend_apply (fun y ↦ l y) (fun _ : B.obj d ↦ false) x
  refine CommSq.HasLift.mk' ⟨lift (col L) b, ?_, CartesianMonoidalCategory.lift_snd ..⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, pre, hl, Equiv.apply_symm_apply]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]; exact sq.w.symm

private def tint (v : Bool) : D.obj d ⟶ Bool := ↾fun z ↦ if stdSimplex.objEquiv z = SimplexCategory.δ 2 then v else false
private abbrev paint (v : Bool) : D ⟶ space := lift (col (tint v)) (𝟙 D)
private theorem untouched (j : Fin 2) (a : ⦋1⦌ ⟶ ⦋1⦌) : a ≫ SimplexCategory.δ j.castSucc ≠ SimplexCategory.δ 2 := by
  intro h
  have eq := congrArg (fun z : ⦋1⦌ ⟶ ⦋2⦌ ↦ z.toOrderHom j) h
  have rhs : (SimplexCategory.δ 2).toOrderHom j = j.castSucc := by fin_cases j <;> rfl
  exact Fin.succAbove_ne j.castSucc _ (eq.trans rhs)
private theorem fixed (j : Fin 2) : stdSimplex.δ j.castSucc ≫ paint true = stdSimplex.δ j.castSucc ≫ paint false := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [paint, Category.assoc, CartesianMonoidalCategory.lift_fst, pre]
    apply congrArg col
    apply ConcreteCategory.hom_ext
    intro z
    change (if stdSimplex.objEquiv z ≫ SimplexCategory.δ j.castSucc = SimplexCategory.δ 2 then true else false) = _
    simp [untouched, tint]
  · simp
private theorem different : paint true ≠ paint false := by
  intro h
  have eq := congrArg (· ≫ fst colors D) h
  simp only [paint, CartesianMonoidalCategory.lift_fst] at eq
  have test := ConcreteCategory.congr_hom (col.injective eq) (stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)))
  simp [tint] at test
private abbrev g := stdSimplex.δ (0 : Fin 3) ≫ paint false
private abbrev f := stdSimplex.δ (1 : Fin 3) ≫ paint false
private def data' : Boundary proj g where
  long := f
  base := 𝟙 D
  target_eq := by
    rw [f, g, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ paint false) ?_
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
  base_last := by simp [g, proj, paint]
  base_long := by simp [f, proj, paint]
private theorem cart : IsCartesianEdge proj g := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn proj g).2
  intro n a b sq _; exact (allLift _ inferInstance).sq_hasLift sq
private def dark : Triangles data' := ⟨paint false, rfl, rfl, CartesianMonoidalCategory.lift_snd ..⟩
private def light : Triangles data' := ⟨paint true, fixed 0, fixed 1, CartesianMonoidalCategory.lift_snd ..⟩

-- The old base is the identity 2-simplex. The missing first face maps to δ₂, not a degeneracy.
example (t : Triangles data') : (stdSimplex.δ (2 : Fin 3) ≫ t.val) ≫ proj = stdSimplex.δ 2 := by
  rw [Category.assoc, t.property.2.2]; exact Category.comp_id _

-- These are genuinely different points of the choice fiber. A prescribed boundary joining
-- them extends to a 1-simplex there, with its actual endpoints, despite their different labels.
example : ∃ h : E ⟶ Choices data',
    vertexEquiv data' (stdSimplex.δ 1 ≫ h) = dark ∧ vertexEquiv data' (stdSimplex.δ 0 ≫ h) = light ∧ dark ≠ light := by
  let a := (vertexEquiv data').symm dark
  let b := (vertexEquiv data').symm light
  let ends := boundaryOneOfVertices (SSet.yonedaEquiv a) (SSet.yonedaEquiv b)
  obtain ⟨h, hh⟩ := extend data' cart (boundary 1).ι ends
  have ev (i : Fin 2) := congrArg (boundary.ι i ≫ ·) hh
  have hl := ev 1
  have hr := ev 0
  rw [← Category.assoc, boundary.ι_ι, boundaryOneOfVertices_face] at hl hr
  refine ⟨h, ?_, ?_, fun e ↦ different (congrArg Subtype.val e).symm⟩
  · change stdSimplex.δ 1 ≫ h = a at hl
    rw [hl, Equiv.apply_symm_apply]
  · change stdSimplex.δ 0 ≫ h = b at hr
    rw [hr, Equiv.apply_symm_apply]

-- A compatible last horn need not fill if its last edge is not Cartesian.
-- In the ordinary interval this would require a monotone sequence (1, 0, 1).
private abbrev collapse : E ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _
private abbrev stay : E ⟶ E := stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)
private def bad : Boundary collapse (𝟙 E) where
  long := stay
  base := stdSimplex.isTerminalObj₀.from _
  target_eq := by
    rw [Category.comp_id]; change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
    rw [← Functor.map_comp]; congr 1; decide
  base_last := stdSimplex.isTerminalObj₀.hom_ext _ _
  base_long := stdSimplex.isTerminalObj₀.hom_ext _ _
private theorem noTriangle (t : Triangles bad) : False := by
  obtain ⟨t, ht, hs, _⟩ := t
  obtain ⟨z, rfl⟩ := stdSimplex.map_surjective t
  have h₀ : SimplexCategory.δ (0 : Fin 3) ≫ z = 𝟙 ⦋1⦌ := stdSimplex.{0}.map_injective (by
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]; exact ht)
  have h₁ : SimplexCategory.δ (1 : Fin 3) ≫ z = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := stdSimplex.{0}.map_injective (by
    rw [Functor.map_comp]; exact hs)
  have a : z.toOrderHom 1 = 0 := congrArg (fun l : ⦋1⦌ ⟶ ⦋1⦌ ↦ l.toOrderHom 0) h₀
  have b : z.toOrderHom 0 = 1 := congrArg (fun l : ⦋1⦌ ⟶ ⦋1⦌ ↦ l.toOrderHom 0) h₁
  have h := z.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)
  rw [a, b] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

example : ¬ Nonempty ((Δ[0] : SSet.{0}) ⟶ Choices bad) ∧ ¬ IsCartesianEdge collapse (𝟙 E) := by
  refine ⟨fun ⟨v⟩ ↦ noTriangle (vertexEquiv bad v), fun h ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_triangle bad h
  exact noTriangle ⟨t, ht⟩

end
end LeanFormalizations.Quasicategories.CartesianTriangleTests
