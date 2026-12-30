module

import LeanFormalizations.Quasicategories.JoinedUndercategory

open CategoryTheory
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

noncomputable example {S T X : SSet.{u}} (r : simplicialJoin S T ⟶ X) :
    joinExtensions r ≅ joinExtensions (joinExtensionsJoinTranspose r) :=
  joinExtensionsJoinIso r

example {S T X : SSet.{u}} (r : simplicialJoin S T ⟶ X) :
    joinExtensionsJoinTranspose r ≫ joinExtensionsProjection (simplicialJoinInl S T ≫ r) =
      simplicialJoinInr S T ≫ r :=
  joinExtensionsJoinTranspose_projection r

example {S T X : SSet.{u}} (r : simplicialJoin S T ⟶ X) :
    (joinExtensionsJoinIso r).inv ≫ joinExtensionsRestrict (simplicialJoinInl S T) r =
      joinExtensionsProjection (joinExtensionsJoinTranspose r) :=
  joinExtensionsJoinIso_inv_restrict r

-- The first edge fixes the ambient undercategory and the transpose projects
-- onto the second edge of the actual joined tetrahedron.
example :
    let S : SSet.{u} := Δ[1]
    let T : SSet.{u} := Δ[1]
    let r := (simplicialJoinStdIso 1 1).hom
    simplicialJoinInl S T ≫ r =
        SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋1⦌) ∧
      joinExtensionsJoinTranspose r ≫
        joinExtensionsProjection (simplicialJoinInl S T ≫ r) =
        SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌) := by
  dsimp only
  constructor
  · exact simplicialJoinStdIso_inl 1 1
  · rw [joinExtensionsJoinTranspose_projection]
    exact simplicialJoinStdIso_inr 1 1

end LeanFormalizations.Quasicategories
