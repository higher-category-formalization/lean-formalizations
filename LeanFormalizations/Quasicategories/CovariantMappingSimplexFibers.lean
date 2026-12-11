module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexBaseChange

/-!
# Vertex fibers of the covariant mapping simplex

The strict fiber of a covariant mapping simplex over a vertex is the value of
the diagram at that vertex, by base change to the standard point.
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L369-L377)
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

set_option backward.isDefEq.respectTransparency false in
/-- Over the standard point, the mapping simplex is isomorphic to the sole
value of the diagram. -/
noncomputable def covariantMappingSimplexZeroIso (A : Fin 1 ⥤ SSet.{u}) :
    covariantMappingSimplex A ≅ A.obj 0 := by
  let pointSimplex (d : SimplexCategoryᵒᵖ) := SimplexCategory.const d.unop ⦋0⦌ 0
  let inclusion : A.obj 0 ⟶ covariantMappingSimplex A :=
    { app := fun d ↦ ↾fun x ↦ ⟨pointSimplex d, x⟩
      naturality := by
        intro d d' r
        apply ConcreteCategory.hom_ext
        intro x
        refine Sigma.ext (SimplexCategory.eq_const_to_zero _).symm (heq_of_eq ?_)
        have h : covariantMappingSimplexFirstVertexMap r (pointSimplex d) = 𝟙 (0 : Fin 1) :=
          Subsingleton.elim _ _
        change (A.obj 0).map r x =
          (A.map (covariantMappingSimplexFirstVertexMap r (pointSimplex d))).app d'
            ((A.obj 0).map r x)
        have hA := congrArg (fun a : A.obj 0 ⟶ A.obj 0 ↦ a.app d') (A.map_id 0)
        rw [h, hA]
        rfl }
  let : ∀ d, IsIso (inclusion.app d) := fun d ↦ (isIso_iff_bijective _).2
    ⟨fun x y h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2, by
      rintro ⟨f, x⟩
      have h : f = pointSimplex d := SimplexCategory.eq_const_to_zero f
      subst f
      exact ⟨x, rfl⟩⟩
  let : IsIso inclusion := NatIso.isIso_of_isIso_app inclusion
  exact (asIso inclusion).symm

/-- The inverse of the zero-dimensional comparison inserts the unique base simplex. -/
theorem covariantMappingSimplexZeroIso_inv_app (A : Fin 1 ⥤ SSet.{u})
    (d : SimplexCategoryᵒᵖ) (x : (A.obj 0).obj d) :
    (covariantMappingSimplexZeroIso A).inv.app d x =
      ⟨SimplexCategory.const d.unop ⦋0⦌ 0, x⟩ := by
  rfl

/-- The actual pullback of the projection along the vertex `i` is the diagram value at `i`. -/
noncomputable def covariantMappingSimplexVertexFiberIso {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (i : Fin (n + 1)) :
    pullback (covariantMappingSimplexProjection A) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
      ≅ A.obj i :=
  (isPullback_covariantMappingSimplexMap A (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).isoPullback.symm ≪≫
    covariantMappingSimplexZeroIso ((SimplexCategory.const ⦋0⦌ ⦋n⦌ i).toOrderHom.toFunctor ⋙ A)

/-- The inverse fiber comparison followed by the total-space projection
includes the mapping simplex over the chosen vertex. -/
theorem covariantMappingSimplexVertexFiberIso_inv_fst {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (i : Fin (n + 1)) :
    (covariantMappingSimplexVertexFiberIso A i).inv ≫ pullback.fst
      (covariantMappingSimplexProjection A) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) =
    (covariantMappingSimplexZeroIso ((SimplexCategory.const ⦋0⦌ ⦋n⦌ i).toOrderHom.toFunctor ⋙ A)).inv ≫
      covariantMappingSimplexMap A (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) := by
  let vertex := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  let comparison := isPullback_covariantMappingSimplexMap A vertex
  let zeroIso := covariantMappingSimplexZeroIso (vertex.toOrderHom.toFunctor ⋙ A)
  change (zeroIso.inv ≫ comparison.isoPullback.hom) ≫ _ = _
  rw [Category.assoc, comparison.isoPullback_hom_fst]

end LeanFormalizations.Quasicategories
