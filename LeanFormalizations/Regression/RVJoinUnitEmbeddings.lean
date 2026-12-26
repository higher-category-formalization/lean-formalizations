module

import LeanFormalizations.Quasicategories.JoinUnitEmbeddings

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace RVJoinUnitEmbeddingsTests

open LeanFormalizations.Quasicategories LeanFormalizations.RVJoinUnitEmbeddings
open AugmentedSimplexCategory

noncomputable section

-- The lower and upper blocks are not both a fixed point: in Δ[1] ⋆ Δ[2]
-- the two vertices of the left block map to 0 and 1; the extreme vertices
-- of the right block map to 2 and 4 in the actual joined Δ[4].
theorem actualLeftBlockMoves (i : Fin 2) :
    (SSet.stdSimplex.asOrderHom
      (SSet.yonedaEquiv
        (viaInl (Δ[1] : SSet.{0}) Δ[2] ≫ (simplicialJoinStdIso 1 2).hom)) i).val =
        i.val := by
  rw [viaInl_eq, simplicialJoinStdIso_inl, SSet.yonedaEquiv_map]
  change ((inl' ⦋1⦌ ⦋2⦌).toOrderHom i).val = i.val
  exact congrArg Fin.val (inl'_eval ⦋1⦌ ⦋2⦌ i)

theorem actualRightBlockMoves (i : Fin 3) :
    (SSet.stdSimplex.asOrderHom
      (SSet.yonedaEquiv
        (viaInr (Δ[1] : SSet.{0}) Δ[2] ≫ (simplicialJoinStdIso 1 2).hom)) i).val =
        2 + i.val := by
  rw [viaInr_eq, simplicialJoinStdIso_inr, SSet.yonedaEquiv_map]
  change ((inr' ⦋1⦌ ⦋2⦌).toOrderHom i).val = 2 + i.val
  exact congrArg Fin.val (inr'_eval ⦋1⦌ ⦋2⦌ i)

theorem actualDifferentBoundaryVertices :
    (SSet.stdSimplex.asOrderHom
      (SSet.yonedaEquiv
        (viaInl (Δ[1] : SSet.{0}) Δ[2] ≫ (simplicialJoinStdIso 1 2).hom)) 1).val ≠
    (SSet.stdSimplex.asOrderHom
      (SSet.yonedaEquiv
        (viaInr (Δ[1] : SSet.{0}) Δ[2] ≫ (simplicialJoinStdIso 1 2).hom)) 0).val := by
  rw [actualLeftBlockMoves, actualRightBlockMoves]
  decide

example : Mono (viaInl (Δ[1] : SSet.{0}) Δ[2]) := by
  rw [viaInl_eq]
  exact LeanFormalizations.RVJoinUnitEmbeddings.mono_inl _ _

example : Mono (viaInr (Δ[1] : SSet.{0}) Δ[2]) := by
  rw [viaInr_eq]
  exact LeanFormalizations.RVJoinUnitEmbeddings.mono_inr _ _

#print axioms actualLeftBlockMoves
#print axioms actualRightBlockMoves
#print axioms actualDifferentBoundaryVertices

end

end RVJoinUnitEmbeddingsTests
