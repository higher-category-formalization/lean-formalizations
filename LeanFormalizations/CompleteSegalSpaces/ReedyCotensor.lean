module

public import LeanFormalizations.CompleteSegalSpaces.HorizontalCotensorWeights
public import LeanFormalizations.CompleteSegalSpaces.HorizontalRestrictionTranspose

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Reedy fibrancy of vertically discrete cotensors

For a Reedy-fibrant simplicial space, restriction along a horizontal
monomorphism is a Kan fibration. This follows by transposing the lifting
tests and using the boundary generation of simplicial monomorphisms.
In particular, cotensoring by a vertically discrete simplicial set
preserves Reedy fibrancy. These are Reedy prerequisites for the
cotensors in Riehl–Verity, *Elements of ∞-Category Theory*,
C.5.5, E.1.3(i), and E.2.1.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private def matchingMapArrowIsoRestriction (X : SimplicialObject SSet.{u}) (n : ℕ) :
    Arrow.mk (matchingMap X n) ≅ Arrow.mk (horizontalRestriction X (SSet.boundary n).ι) :=
  Arrow.isoMk (horizontalWeightedLimitStdSimplex X n).symm (Iso.refl _)
    (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Horizontal restriction in a Reedy-fibrant simplicial space is a Kan
fibration for every monomorphism of simplicial weights. -/
theorem horizontalRestriction_fibration_of_isReedyFibrant {W : SimplicialObject SSet.{u}}
    (hX : IsReedyFibrant W) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    Fibration (horizontalRestriction W i) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B j hj
  apply (horizontalRestriction_hasLiftingProperty_iff_transpose W i j).2
  suffices allMonos : (monomorphisms SSet.{u}).rlp
      (horizontalRestriction (transposeSimplicialSpace W) j) from allMonos i inferInstance
  rw [SSet.rlp_monomorphisms]
  rintro P Q k ⟨n⟩
  apply (horizontalRestriction_hasLiftingProperty_iff_transpose W (SSet.boundary n).ι j).1
  exact (HasLiftingProperty.iff_of_arrow_iso_right j (matchingMapArrowIsoRestriction W n)).1
    ((SSet.modelCategoryQuillen.fibration_iff _).1 (hX n) j hj)

set_option backward.isDefEq.respectTransparency false in
private theorem mono_tensorLeft_map (K : SSet.{u}) {L M : SSet.{u}} (i : L ⟶ M)
    [Mono i] : Mono (K ◁ i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  rintro ⟨x, y⟩ ⟨x', y'⟩ eq
  have h : (x, (i.app d) y) = (x', (i.app d) y') := eq
  have hi : Mono (i.app d) := (NatTrans.mono_iff_mono_app i).1 inferInstance d
  have h₁ : x = x' := congrArg (fun z : K.obj d × M.obj d => z.1) h
  have h₂ : (i.app d) y = (i.app d) y' := congrArg (fun z : K.obj d × M.obj d => z.2) h
  exact Prod.ext h₁ ((mono_iff_injective _).1 hi h₂)

set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient cotensor of a Reedy-fibrant simplicial space by a
vertically discrete simplicial set is Reedy fibrant. -/
theorem isReedyFibrant_verticallyDiscreteCotensor {X : SimplicialObject SSet.{u}}
    (hX : IsReedyFibrant X) (K : SSet.{u}) :
    IsReedyFibrant ((ihom (verticallyDiscrete.obj K)).obj X) := by
  intro n
  let Y := (ihom (verticallyDiscrete.obj K)).obj X
  let i := (SSet.boundary.{u} n).ι
  let eRestriction : Arrow.mk (horizontalRestriction Y i) ≅
      Arrow.mk (horizontalRestriction X (K ◁ i)) :=
    Arrow.isoMk (horizontalWeightedLimitCotensorIso K Δ[n] X)
      (horizontalWeightedLimitCotensorIso K ∂Δ[n] X)
      (horizontalWeightedLimitCotensorIso_restriction K i X).symm
  let e := matchingMapArrowIsoRestriction Y n ≪≫ eRestriction
  let _ : Mono (K ◁ i) := mono_tensorLeft_map K i
  have h := horizontalRestriction_fibration_of_isReedyFibrant hX (K ◁ i)
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B j hj
  exact (HasLiftingProperty.iff_of_arrow_iso_right j e).2
    ((SSet.modelCategoryQuillen.fibration_iff _).1 h j hj)

-- Test an inner horn inclusion and the degree-one matching map after
-- cotensoring a coherent nerve of a directed walking arrow by a 2-simplex.
example :
    let X := coherentNerve.obj (CategoryTheory.nerve (Fin 2))
    Fibration (horizontalRestriction X (SSet.horn 2 (1 : Fin 3)).ι) ∧
      Fibration (matchingMap ((ihom (verticallyDiscrete.obj (Δ[2] : SSet.{0}))).obj X) 1) := by
  intro X
  have hX : IsReedyFibrant X := coherentNerve_isReedyFibrant_of_quasicategory _
  exact ⟨horizontalRestriction_fibration_of_isReedyFibrant hX _,
    isReedyFibrant_verticallyDiscreteCotensor hX _ 1⟩

end LeanFormalizations.CompleteSegalSpaces
