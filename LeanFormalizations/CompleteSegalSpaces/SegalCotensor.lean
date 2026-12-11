module

public import LeanFormalizations.CompleteSegalSpaces.ReedyCotensor
public import LeanFormalizations.CompleteSegalSpaces.Segal
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Cotensors of Segal spaces

The horn condition of a Segal space makes restrictions of its transpose
along monomorphisms into inner fibrations. By transposing again, the
original horizontal restrictions along inner anodyne extensions lift
against all vertical monomorphisms. Stability of inner anodyne extensions
under products then gives the Segal part of the cotensor construction
in Riehl–Verity, *Elements of ∞-Category Theory*, E.1.3(i) and E.2.1(ii).
-/

public section

open CategoryTheory MonoidalCategory MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- In the transpose of a Segal space, restriction along a monomorphism of
weights is an inner fibration. -/
theorem innerFibration_transposeHorizontalRestriction_of_isSegalSpace
    {W : SimplicialObject SSet.{u}} (hW : IsSegalSpace W)
    {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    SSet.InnerFibration (horizontalRestriction (transposeSimplicialSpace W) j) := by
  rw [SSet.innerFibration_iff]
  rintro U V k @⟨n, i, h0, hn⟩
  apply (horizontalRestriction_hasLiftingProperty_iff_transpose W (SSet.horn (n + 2) i).ι j).1
  have h : (monomorphisms SSet.{u}).rlp (horizontalRestriction W (SSet.horn (n + 2) i).ι) := by
    rw [SSet.rlp_monomorphisms]
    exact hW.2 n i h0 hn
  exact h j inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Horizontal restriction of a Segal space along any inner anodyne extension
has the right lifting property against all vertical monomorphisms. -/
theorem horizontalRestriction_rlp_monomorphisms_of_innerAnodyne
    {W : SimplicialObject SSet.{u}} (hW : IsSegalSpace W)
    {K L : SSet.{u}} {i : K ⟶ L} (hi : SSet.innerAnodyneExtensions i) :
    (monomorphisms SSet.{u}).rlp (horizontalRestriction W i) := by
  intro A B j hj
  let _ : Mono j := hj
  apply (horizontalRestriction_hasLiftingProperty_iff_transpose W i j).2
  rw [SSet.innerAnodyneExtensions_eq_llp_rlp] at hi
  let _ := innerFibration_transposeHorizontalRestriction_of_isSegalSpace hW j
  exact hi _ (SSet.mem_innerFibrations _)

set_option backward.isDefEq.respectTransparency false in
/-- The ambient cotensor of a Segal space by a vertically discrete simplicial
set is a Segal space. -/
theorem isSegalSpace_verticallyDiscreteCotensor {W : SimplicialObject SSet.{u}}
    (hW : IsSegalSpace W) (K : SSet.{u}) :
    IsSegalSpace ((ihom (verticallyDiscrete.obj K)).obj W) := by
  refine ⟨isReedyFibrant_verticallyDiscreteCotensor hW.1 K, ?_⟩
  intro n i h0 hn
  rw [← SSet.rlp_monomorphisms]
  intro A B j hj
  let Y := (ihom (verticallyDiscrete.obj K)).obj W
  let k := (SSet.horn.{u} (n + 2) i).ι
  let e : Arrow.mk (horizontalRestriction Y k) ≅ Arrow.mk (horizontalRestriction W (K ◁ k)) :=
    Arrow.isoMk (horizontalWeightedLimitCotensorIso K Δ[n + 2] W)
      (horizontalWeightedLimitCotensorIso K Λ[n + 2, i] W)
      (horizontalWeightedLimitCotensorIso_restriction K k W).symm
  have hk : SSet.innerAnodyneExtensions k := SSet.innerAnodyneExtensions.horn_ι h0 hn
  exact (HasLiftingProperty.iff_of_arrow_iso_right j e).2
    (horizontalRestriction_rlp_monomorphisms_of_innerAnodyne hW (hk.whiskerLeft K) j hj)

-- For the coherent nerve of a directed walking arrow, the cotensor by
-- a 2-simplex has the actual Segal lifting test for the inner 3-horn.
example :
    let W := coherentNerve.obj (CategoryTheory.nerve (Fin 2))
    let Y := (ihom (verticallyDiscrete.obj (Δ[2] : SSet.{0}))).obj W
    HasLiftingProperty (SSet.boundary 1).ι (horizontalRestriction Y (SSet.horn 3 (1 : Fin 4)).ι) := by
  intro W Y
  have hW : IsSegalSpace W := coherentNerve_isSegalSpace_of_quasicategory _
  exact (isSegalSpace_verticallyDiscreteCotensor hW Δ[2]).2 1 1 (by decide) (by decide) _
    (SSet.modelCategoryQuillen.boundary_ι_mem_I 1)

end LeanFormalizations.CompleteSegalSpaces
