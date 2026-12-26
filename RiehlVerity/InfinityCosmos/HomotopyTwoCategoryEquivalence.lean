module

public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryRepresentables
public import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
public import RiehlVerity.InfinityCosmos.HomotopyTwoCategory
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Representable equivalences in the homotopy 2-category

Riehl–Verity, *Elements of ∞-Category Theory*, Theorem 1.4.7(i) ⇒ (ii).
Postcomposition with a representable equivalence induces equivalences of
ordinary homotopy categories. Lift the identity at the target to obtain an
inverse and an invertible counit. At the source lift the whiskered counit
by full faithfulness. This gives the objectwise comparison used in 10.3.1.
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory
open scoped Simplicial

universe v u w

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

-- At an arbitrary complete Segal space the forward 1-cell is exactly
-- the chosen comparison from the coherent nerve of its zero row.
open CompleteSegalSpaces in
example (X : CompleteSegalSpace.{u}) :
    ∃ e : Bicategory.Equivalence (of (coherentNerveOnQCat.obj
        (rowZeroOnCompleteSegalSpaces.obj X))) (of X),
      e.hom = ofHom (coherentNerveRowZeroComparison X) :=
  ⟨equivalenceOfRepresentableEquivalence completeSegalSpaceInfinityCosmos
    (isRepresentableEquivalence_coherentNerveRowZeroComparison X), rfl⟩

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
