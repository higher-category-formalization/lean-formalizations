module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveVerticalNaturality
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates for the vertical standard-simplex adjunctions

A map of vertical standard simplices induces a map of external products.
Under the evaluation adjunctions its right mate restricts the vertical
simplices of a simplicial space. The calculation uses evaluation at the
identity simplex and simplicial Yoneda. It supplies the vertical maps for
the external products in Riehl–Verity, *Elements of ∞-Category Theory*,
Proposition E.2.2(ii).
-/

public section

open CategoryTheory Functor MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- External product with a vertical standard simplex, functorially in that simplex. -/
abbrev externalStandardSimplexFunctors :
    SimplexCategory ⥤ SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  SSet.stdSimplex ⋙ tensoringRight SSet.{u} ⋙
    (whiskeringLeft _ _ _).obj (Functor.const SimplexCategoryᵒᵖ : Type u ⥤ SSet.{u}) ⋙
    whiskeringRight SimplexCategoryᵒᵖ (Type u) SSet.{u}

/-- The column restriction is the right adjoint mate of the external-product map. -/
theorem externalStandardSimplexFunctors_map_mate {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) :
    conjugateEquiv (verticalSimplexAdjunction.{u} k) (verticalSimplexAdjunction.{u} n)
      (externalStandardSimplexFunctors.map θ) =
        horizontalColumnFunctors.{u}.map θ.op := by
  let mate := conjugateEquiv (verticalSimplexAdjunction.{u} k) (verticalSimplexAdjunction.{u} n)
    (externalStandardSimplexFunctors.map θ)
  ext X d a
  change (mate.app X).app d a = (X.obj d).map θ.op a
  let z : ((((externalStandardSimplex n).obj ((horizontalColumnFunctor k).obj X)).obj d).obj
      (op ⦋n⦌)) := (a, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  have h₀ := congrArg
    (fun f : (externalStandardSimplex n).obj ((horizontalColumnFunctor k).obj X) ⟶ X =>
      (f.app d).app (op ⦋n⦌))
    (conjugateEquiv_counit (verticalSimplexAdjunction k) (verticalSimplexAdjunction n)
      (externalStandardSimplexFunctors.map θ) X)
  have h := ConcreteCategory.congr_hom h₀ z
  change (((verticalSimplexAdjunction n).counit.app X).app d).app (op ⦋n⦌)
      ((mate.app X).app d a, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
    (((verticalSimplexAdjunction k).counit.app X).app d).app (op ⦋n⦌)
      (a, (SSet.stdSimplex.map θ).app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) at h
  have hθ : (SSet.stdSimplex.map θ).app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
      SSet.stdSimplex.objEquiv.symm θ := by
    rw [← SSet.yonedaEquiv_map, ← SSet.yonedaEquiv_comp, Category.id_comp]
  rw [verticalSimplexAdjunction_counit_app_apply, verticalSimplexAdjunction_counit_app_apply,
    SSet.yonedaEquiv_symm_app_id, hθ, SSet.yonedaEquiv_symm_app_objEquiv_symm] at h
  exact h

-- The two vertex inclusions induce their respective vertical face maps.
example (i : Fin 2) :
    conjugateEquiv (verticalSimplexAdjunction.{0} 1) (verticalSimplexAdjunction.{0} 0)
      (externalStandardSimplexFunctors.map (SimplexCategory.δ i)) =
        horizontalColumnFunctors.{0}.map (SimplexCategory.δ i).op :=
  externalStandardSimplexFunctors_map_mate _

end LeanFormalizations.CompleteSegalSpaces
