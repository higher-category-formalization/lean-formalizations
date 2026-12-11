module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Covariant mapping simplices

A simplex of the mapping simplex of a covariant diagram over `[n]` consists
of a base simplex and a simplex in the diagram object at its first vertex.
This is the covariant dual of the mapping simplex in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L350-L377),
used in [HTT §4.1.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L478-L493).
-/

open CategoryTheory Opposite
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- On a simplex of `[n]`, restriction moves its first vertex forward. -/
def covariantMappingSimplexFirstVertexMap {n : ℕ} {m m' : SimplexCategoryᵒᵖ} (r : m ⟶ m')
    (f : m.unop ⟶ ⦋n⦌) : (f.toOrderHom 0 : Fin (n + 1)) ⟶ (r.unop ≫ f).toOrderHom 0 :=
  homOfLE (f.toOrderHom.monotone (Fin.zero_le (r.unop.toOrderHom 0)))

set_option backward.isDefEq.respectTransparency false in
/-- The covariant mapping simplex of a diagram of simplicial sets over `[n]`. -/
@[expose] def covariantMappingSimplex {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) : SSet.{u} where
  obj m := Σ f : m.unop ⟶ ⦋n⦌, (A.obj (f.toOrderHom 0)).obj m
  map {m m'} r := ↾fun ⟨f, x⟩ ↦
    ⟨r.unop ≫ f, (A.map (covariantMappingSimplexFirstVertexMap r f)).app m'
      ((A.obj (f.toOrderHom 0)).map r x)⟩
  map_id m := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    refine Sigma.ext (Category.id_comp f) (heq_of_eq ?_)
    have h : covariantMappingSimplexFirstVertexMap (𝟙 m) f = 𝟙 (f.toOrderHom 0) :=
      Subsingleton.elim _ _
    change (A.map (covariantMappingSimplexFirstVertexMap (𝟙 m) f)).app m
      ((A.obj (f.toOrderHom 0)).map (𝟙 m) x) = x
    have hA := congrArg (fun a : A.obj (f.toOrderHom 0) ⟶ A.obj (f.toOrderHom 0) ↦ a.app m)
      (A.map_id (f.toOrderHom 0))
    rw [h, hA, (A.obj (f.toOrderHom 0)).map_id m]
    rfl
  map_comp {m m' m''} r s := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    refine Sigma.ext (Category.assoc s.unop r.unop f) (heq_of_eq ?_)
    let a := covariantMappingSimplexFirstVertexMap r f
    let b := covariantMappingSimplexFirstVertexMap s (r.unop ≫ f)
    have h : covariantMappingSimplexFirstVertexMap (r ≫ s) f = a ≫ b := Subsingleton.elim _ _
    change (A.map (covariantMappingSimplexFirstVertexMap (r ≫ s) f)).app m''
        ((A.obj _).map (r ≫ s) x) =
      (A.map b).app m'' ((A.obj _).map s ((A.map a).app m' ((A.obj _).map r x)))
    simp only [h, Functor.map_comp, NatTrans.comp_app, types_comp_apply]
    exact congrArg ((A.map b).app m'')
      (ConcreteCategory.congr_hom ((A.map a).naturality s) ((A.obj _).map r x))

/-- The projection of a covariant mapping simplex onto its standard simplex. -/
@[expose] def covariantMappingSimplexProjection {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    covariantMappingSimplex A ⟶ Δ[n] where
  app m := ↾fun x ↦ SSet.stdSimplex.objEquiv.symm x.1
  naturality {m m'} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    exact (SSet.stdSimplex.map_objEquiv_symm f r).symm

end LeanFormalizations.Quasicategories
