module

public import LeanFormalizations.Quasicategories.JoinCutIndex

/-!
# Evaluating the standard-simplex join comparison

Under the comparison for HTT Definition 1.2.8.1, a generator in the
pointwise join of two representables applies their ordered sum of maps
after the underlying map of the indexing arrow.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory.ExternalProduct Simplicial

universe u

namespace LeanFormalizations.Quasicategories

local notation "joinUnit" => augmentedOrdinalSum.lanUnit

private theorem augmentedJoinStdUnit_apply (p q : SimplexCategory)
    (L R : AugmentedSimplexCategoryᵒᵖ)
    (x : (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p)).obj L)
    (y : (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj q)).obj R) :
    (augmentedJoinStdUnit.{u} p q).app (L, R) (x, y) =
      ULift.up (((terminalAugmentationStdIso p).hom.app L x).down ⊗ₘ
        ((terminalAugmentationStdIso q).hom.app R y).down) := by
  unfold augmentedJoinStdUnit
  rfl

/-- The existing representable comparison sends a pointwise join generator to the
ordered sum of its two representable maps after the index map. -/
theorem augmentedJoinStdIso_apply_index (p q : SimplexCategory) (K : AugmentedSimplexCategory)
    (A : JoinIndex K)
    (x : (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p)).obj A.left.1)
    (y : (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj q)).obj A.left.2) :
    (augmentedJoinStdIso.{u} p q).hom.app (op K)
      ((((joinUnit).app (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p) ⊠
          terminalAugmentation.{u}.obj (SSet.stdSimplex.obj q))).app A.left ≫
        (augmentedJoinBifunctor.obj (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p),
          terminalAugmentation.{u}.obj (SSet.stdSimplex.obj q))).map A.hom) (x, y)) =
      ULift.up (A.hom.unop ≫
        (((terminalAugmentationStdIso p).hom.app A.left.1 x).down ⊗ₘ
          ((terminalAugmentationStdIso q).hom.app A.left.2 y).down)) := by
  let e := (augmentedJoinStdIso.{u} p q).hom
  let J := augmentedJoinBifunctor.obj (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p),
    terminalAugmentation.{u}.obj (SSet.stdSimplex.obj q))
  let Y := uliftYoneda.{u}.obj ((WithInitial.of p : AugmentedSimplexCategory) ⊗ WithInitial.of q)
  let U := (joinUnit).app (terminalAugmentation.{u}.obj (SSet.stdSimplex.obj p) ⊠
    terminalAugmentation.{u}.obj (SSet.stdSimplex.obj q))
  change e.app (op K) (J.map A.hom (U.app A.left (x, y))) = _
  have h := NatTrans.congr_app (augmentedJoinStdIso_fac.{u} p q) A.left
  calc
    e.app (op K) (J.map A.hom (U.app A.left (x, y))) =
        Y.map A.hom (e.app (augmentedOrdinalSum.obj A.left) (U.app A.left (x, y))) :=
      ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) (e.naturality A.hom) (U.app A.left (x, y))
    _ = Y.map A.hom ((augmentedJoinStdUnit p q).app A.left (x, y)) :=
      congrArg (fun t ↦ Y.map A.hom t)
        (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h (x, y))
    _ = _ := by
      rw [augmentedJoinStdUnit_apply]
      rfl

-- The generator with left vertex 1 and right vertex 0 has vertices [1, 2] in [3].
example :
    let X := terminalAugmentation.{u}.obj (Δ[1] : SSet.{u})
    let K : AugmentedSimplexCategory := .of ⦋1⦌
    let A : JoinIndex K := CostructuredArrow.mk (Y := (op (.of ⦋0⦌), op (.of ⦋0⦌))) (𝟙 _)
    let x : X.obj A.left.1 := by
      change (Δ[1] : SSet.{u}).obj (op ⦋0⦌)
      exact SSet.stdSimplex.const 1 1 _
    let y : X.obj A.left.2 := by
      change (Δ[1] : SSet.{u}).obj (op ⦋0⦌)
      exact SSet.stdSimplex.const 1 0 _
    (augmentedJoinStdIso.{u} ⦋1⦌ ⦋1⦌).hom.app (op K)
      ((((joinUnit).app (X ⊠ X)).app A.left ≫ (augmentedJoinBifunctor.obj (X, X)).map A.hom)
        (x, y)) =
      ULift.up (show K ⟶ WithInitial.of ⦋3⦌ from SimplexCategory.mkOfLe 1 2 (by decide)) := by
  dsimp only
  rw [augmentedJoinStdIso_apply_index]
  apply congrArg ULift.up
  change (𝟙 ⦋1⦌) ≫ AugmentedSimplexCategory.tensorHomOf (⦋0⦌.const ⦋1⦌ 1) (⦋0⦌.const ⦋1⦌ 0) =
    SimplexCategory.mkOfLe 1 2 (by decide)
  rw [Category.id_comp]
  decide

-- With an empty left segment, both vertices lie in the right block.
example :
    let X := terminalAugmentation.{u}.obj (Δ[1] : SSet.{u})
    let K : AugmentedSimplexCategory := .of ⦋1⦌
    let A : JoinIndex K := CostructuredArrow.mk (Y := (op .star, op (.of ⦋1⦌))) (𝟙 _)
    let x : X.obj A.left.1 := by
      change PUnit
      exact PUnit.unit
    let y : X.obj A.left.2 := by
      change (Δ[1] : SSet.{u}).obj (op ⦋1⦌)
      exact SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    (augmentedJoinStdIso.{u} ⦋1⦌ ⦋1⦌).hom.app (op K)
      ((((joinUnit).app (X ⊠ X)).app A.left ≫ (augmentedJoinBifunctor.obj (X, X)).map A.hom)
        (x, y)) =
      ULift.up (show K ⟶ WithInitial.of ⦋3⦌ from SimplexCategory.mkOfLe 2 3 (by decide)) := by
  dsimp only
  rw [augmentedJoinStdIso_apply_index]
  apply congrArg ULift.up
  change (𝟙 ⦋1⦌) ≫ AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌ =
    SimplexCategory.mkOfLe 2 3 (by decide)
  rw [Category.id_comp]
  decide

end LeanFormalizations.Quasicategories
