module

import LeanFormalizations.Quasicategories.SimplicialJoinCoproduct

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

example (X Y : SSet.{u}) :
    Mono (coprod.desc (simplicialJoinInl X Y) (simplicialJoinInr X Y)) :=
  simplicialJoin_coprod_desc_mono X Y

example {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    coprod.desc (simplicialJoinInl X Y) (simplicialJoinInr X Y) ≫
      simplicialJoinBifunctor.map (f ×ₘ g) =
    coprod.map f g ≫ coprod.desc (simplicialJoinInl X' Y') (simplicialJoinInr X' Y') :=
  simplicialJoin_coprod_desc_naturality f g

-- Under the standard join isomorphism, the two coproduct vertices land in
-- the two distinct positions of the actual joined interval.
example :
    let point : SSet.{u} := Δ[0]
    let comparison :=
      coprod.desc (simplicialJoinInl point point) (simplicialJoinInr point point) ≫
        (simplicialJoinStdIso 0 0).hom
    coprod.inl ≫ comparison =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ∧
      coprod.inr ≫ comparison =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  dsimp only
  constructor
  · rw [← Category.assoc, coprod.inl_desc, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    change (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 = 0
    rw [AugmentedSimplexCategory.inl'_eval]
    exact Fin.ext rfl
  · rw [← Category.assoc, coprod.inr_desc, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    change (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0 = 1
    rw [AugmentedSimplexCategory.inr'_eval]
    exact Fin.ext rfl

end LeanFormalizations.Quasicategories
