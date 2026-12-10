module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveExternalProduct

import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Vertical naturality of the coherent nerve column comparison

The column of the coherent nerve in vertical degree `n` is the exponential
by `I[n]`. A map of vertical ordinals induces restriction along the
corresponding map of ordinal groupoid nerves. This is the vertical action in
the bidegree formula of Riehl–Verity, *Elements of ∞-Category Theory*,
Proposition E.2.2(ii).
-/

public section

open CategoryTheory Functor MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The family of horizontal column evaluations, as a functor in the vertical index. -/
abbrev horizontalColumnFunctors :
    SimplexCategoryᵒᵖ ⥤ SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  evaluation SimplexCategoryᵒᵖ (Type u) ⋙ whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)

/-- The horizontal column comparison is natural in the vertical ordinal.
The right-hand functor acts by precomposition on its internal homs. -/
@[expose]
def coherentNerveHorizontalColumnsIso :
    horizontalColumnFunctors.{u} ⋙ (whiskeringLeft _ _ _).obj coherentNerve ≅
      ordinalGroupoidNerve.{u}.op ⋙ internalHom :=
  NatIso.ofComponents (fun n ↦ coherentNerveHorizontalColumnIso n.unop.len) (fun {n n'} θ ↦ by
    ext A m x
    change ((coherentNerveHorizontalColumnIso n'.unop.len).hom.app A).app m
      (((coherentNerve.obj A).obj m).map θ.unop.op x) =
      ((pre (ordinalGroupoidNerve.map θ.unop)).app A).app m
        (((coherentNerveHorizontalColumnIso n.unop.len).hom.app A).app m x)
    rw [coherentNerveHorizontalColumnIso_hom_app_apply,
      coherentNerveHorizontalColumnIso_hom_app_apply]
    rw [coherentNerveSimplexEquiv_vertical, ← SSet.yonedaEquiv_comp, curry_pre_app,
      ← Category.assoc, ← BraidedCategory.braiding_inv_naturality_left, Category.assoc])

/-- At each degree, the family restricts to the existing column comparison. -/
theorem coherentNerveHorizontalColumnsIso_app (n : ℕ) :
    (coherentNerveHorizontalColumnsIso.{u}).app (op ⦋n⦌) =
      coherentNerveHorizontalColumnIso n :=
  rfl

-- In degree one both faces commute with the column comparisons.
example (i : Fin 2) :
    let face : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ i
    (horizontalColumnFunctors.{0} ⋙ (whiskeringLeft _ _ _).obj coherentNerve).map face.op ≫
        coherentNerveHorizontalColumnsIso.hom.app (op ⦋0⦌) =
      coherentNerveHorizontalColumnsIso.hom.app (op ⦋1⦌) ≫
        (ordinalGroupoidNerve.{0}.op ⋙ internalHom).map face.op := by
  intro face
  exact coherentNerveHorizontalColumnsIso.hom.naturality face.op

end LeanFormalizations.CompleteSegalSpaces
