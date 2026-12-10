module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveExternalProduct

import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Mapping spaces into the coherent nerve

Simplicial spaces are cartesian closed by their equivalence with presheaves
on the product of the simplex categories. The horizontal simplicial hom out
of a space is the zero row of its internal hom. For a space of the form
`B □ Δ[n]`, the horizontal hom into a coherent nerve agrees with the
simplicial hom out of its realization. This is the calculation on external
products in Riehl–Verity, *Elements of ∞-Category Theory*, E.2.2(ii).
-/

public section

open CategoryTheory Functor MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The pointwise cartesian structure on simplicial spaces is closed. -/
noncomputable instance simplicialSpaceMonoidalClosed : MonoidalClosed (SimplicialObject SSet.{u}) :=
  cartesianClosedOfEquiv bisimplicialPresheafEquivalence.{u}.symm

private def externalProductDegreeIso (K B : SSet.{u}) (m d : SimplexCategoryᵒᵖ) (n : ℕ) :
    (((externalStandardSimplex n).obj (K ⊗ B)).obj m).obj d ≅
      (((verticallyDiscrete.obj K) ⊗ (externalStandardSimplex n).obj B).obj m).obj d :=
  (Equiv.prodAssoc _ _ _).toIso

private def externalProductLevelIso (K B : SSet.{u}) (m : SimplexCategoryᵒᵖ) (n : ℕ) :
    ((externalStandardSimplex n).obj (K ⊗ B)).obj m ≅
      ((verticallyDiscrete.obj K) ⊗ (externalStandardSimplex n).obj B).obj m :=
  NatIso.ofComponents (fun d ↦ externalProductDegreeIso K B m d n) (fun θ ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    rfl)

private def externalProductObjectIso (K B : SSet.{u}) (n : ℕ) :
    (externalStandardSimplex n).obj (K ⊗ B) ≅
      (verticallyDiscrete.obj K) ⊗ (externalStandardSimplex n).obj B :=
  NatIso.ofComponents (fun m ↦ externalProductLevelIso K B m n) (fun θ ↦ by
    ext d x
    rfl)

private def externalProductTensorIso (B : SSet.{u}) (n : ℕ) :
    tensorRight B ⋙ externalStandardSimplex n ≅
      verticallyDiscrete ⋙ tensorRight ((externalStandardSimplex n).obj B) :=
  NatIso.ofComponents (fun K ↦ externalProductObjectIso K B n) (fun f ↦ by
    ext m d x
    rfl)

private noncomputable def realizationTensorLeftIso (n : ℕ) (B : SSet.{u}) :
    (verticallyDiscrete ⋙ tensorLeft ((externalStandardSimplex n).obj B)) ⋙
      coherentNerveRealization ≅
    tensorLeft (coherentNerveRealization.obj ((externalStandardSimplex n).obj B)) :=
  let K := ordinalGroupoidNerve.{u}.obj ⦋n⦌
  let X := (externalStandardSimplex n).obj B
  let realizationIso := coherentNerveRealizationExternalStandardSimplexIso n
  isoWhiskerRight (isoWhiskerLeft verticallyDiscrete (BraidedCategory.tensorLeftIsoTensorRight X))
      coherentNerveRealization ≪≫
    isoWhiskerRight (externalProductTensorIso B n).symm coherentNerveRealization ≪≫
    Functor.associator (tensorRight B) (externalStandardSimplex n) coherentNerveRealization ≪≫
    isoWhiskerLeft (tensorRight B) realizationIso ≪≫
    (tensorRightTensor B K).symm ≪≫
    (BraidedCategory.tensorLeftIsoTensorRight (B ⊗ K)).symm ≪≫
    (curriedTensor SSet).mapIso (realizationIso.app B).symm

/-- For an external product with a vertical standard simplex, the zero row of
the internal hom into a coherent nerve is the simplicial internal hom out of
the realization of that external product. -/
noncomputable def coherentNerveMappingSpaceExternalStandardSimplexIso (n : ℕ) (B : SSet.{u}) :
    coherentNerve ⋙ ihom ((externalStandardSimplex n).obj B) ⋙ rowZero ≅
      ihom (coherentNerveRealization.obj ((externalStandardSimplex n).obj B)) :=
  let X := (externalStandardSimplex n).obj B
  let adj := (verticallyDiscreteAdjRowZero.comp (ihom.adjunction X)).comp coherentNerveAdjunction
  (adj.ofNatIsoLeft (realizationTensorLeftIso n B)).rightAdjointUniq
    (ihom.adjunction (coherentNerveRealization.obj X))

-- Take the external product of walking arrows as source and the coherent nerve
-- of the walking arrow as target.
noncomputable example :
    let X := (externalStandardSimplex.{0} 1).obj Δ[1]
    rowZero.obj ((ihom X).obj (coherentNerve.obj Δ[1])) ≅
      (ihom (coherentNerveRealization.obj X)).obj Δ[1] :=
  (coherentNerveMappingSpaceExternalStandardSimplexIso 1 (Δ[1] : SSet.{0})).app Δ[1]

end LeanFormalizations.CompleteSegalSpaces
