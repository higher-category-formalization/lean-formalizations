module

import LeanFormalizations.Quasicategories.JoinedOvercategory

open CategoryTheory
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

noncomputable example {P K X : SSet.{u}} (r : simplicialJoin P K ⟶ X) :
    leftJoinExtensions r ≅ leftJoinExtensions (leftJoinExtensionsJoinTranspose r) :=
  leftJoinExtensionsJoinIso r

example {P K X : SSet.{u}} (r : simplicialJoin P K ⟶ X) :
    (leftJoinExtensionsJoinIso r).inv ≫ leftJoinExtensionsRestrict (simplicialJoinInr P K) r =
      leftJoinExtensionsProjection (leftJoinExtensionsJoinTranspose r) :=
  leftJoinExtensionsJoinIso_inv_restrict r

-- Both fixed factors move. The transposed diagram projects to the first
-- block of the actual joined tetrahedron and fixes the second block.
example :
    let P : SSet.{u} := Δ[1]
    let K : SSet.{u} := Δ[1]
    let r := (simplicialJoinStdIso 1 1).hom
    leftJoinExtensionsJoinTranspose r ≫
        leftJoinExtensionsProjection (simplicialJoinInr P K ≫ r) =
        SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋1⦌) ∧
      simplicialJoinInr P K ≫ r =
        SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌) := by
  dsimp only
  constructor
  · rw [leftJoinExtensionsJoinTranspose_projection]
    exact simplicialJoinStdIso_inl 1 1
  · exact simplicialJoinStdIso_inr 1 1

end LeanFormalizations.Quasicategories
