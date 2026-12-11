module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplex
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Base change of covariant mapping simplices

Restricting the diagram along a simplex operator gives an actual pullback
of the mapping simplex projection. This is the covariant form of the
[base-change remark in HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L369-L377).
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on mapping simplices postcomposes the base simplex
and keeps its fiber coordinate. -/
@[expose] def covariantMappingSimplexMap {m n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    covariantMappingSimplex (g.toOrderHom.toFunctor ⋙ A) ⟶ covariantMappingSimplex A where
  app _ := ↾fun ⟨f, x⟩ ↦ ⟨f ≫ g, x⟩
  naturality {d d'} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    refine Sigma.ext (Category.assoc r.unop f g) (heq_of_eq ?_)
    have h : g.toOrderHom.toFunctor.map (covariantMappingSimplexFirstVertexMap r f) =
        covariantMappingSimplexFirstVertexMap r (f ≫ g) := Subsingleton.elim _ _
    change (A.map (g.toOrderHom.toFunctor.map (covariantMappingSimplexFirstVertexMap r f))).app d'
        ((A.obj _).map r x) =
      (A.map (covariantMappingSimplexFirstVertexMap r (f ≫ g))).app d' ((A.obj _).map r x)
    rw [h]
    rfl

/-- For any simplex operator, the mapping simplex of the restricted diagram
is the pullback of the original mapping simplex over the new base. -/
theorem isPullback_covariantMappingSimplexMap {m n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    IsPullback (covariantMappingSimplexMap A g)
      (covariantMappingSimplexProjection (g.toOrderHom.toFunctor ⋙ A))
      (covariantMappingSimplexProjection A) (stdSimplex.map g) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    exact stdSimplex.objEquiv_symm_comp f g
  · rintro ⟨f, x⟩ ⟨f', x'⟩ ⟨h, h'⟩
    have hf : f = f' := stdSimplex.objEquiv.symm.injective h'
    subst f'
    change (⟨f ≫ g, x⟩ : (covariantMappingSimplex A).obj d) = ⟨f ≫ g, x'⟩ at h
    exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h).2
  · rintro ⟨f, x⟩ y h
    let f' := stdSimplex.objEquiv y
    have hf : f = f' ≫ g := stdSimplex.objEquiv.symm.injective (by
      rw [stdSimplex.objEquiv_symm_comp]
      exact h.trans (congrArg ((stdSimplex.map g).app d) (Equiv.symm_apply_apply _ _).symm))
    subst f
    exact ⟨⟨f', x⟩, rfl, Equiv.symm_apply_apply _ _⟩

end LeanFormalizations.Quasicategories
