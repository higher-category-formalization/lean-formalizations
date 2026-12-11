/-
Portions adapted from Mathlib code by Jack McKoen and Joël Riou, copyright (c) 2026.
Released under Apache 2.0. See LICENSES/Mathlib-Apache-2.0.txt.
-/
module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Braided.PushoutObjObj
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex

/-!
# Cartesian pushout-products and left fibrations

The regular pairing for the Cartesian boundary–horn union attaches only
left horns when the given horn has index below the last vertex. The
pushout-product and internal-hom adjunction then gives the comparisons of
HTT Corollaries 2.1.2.7 and 2.1.2.9.

The pairing and adjunction arguments adapt Mathlib's implementations in
[`Inner/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/Basic.lean#L134-L145)
and [`PushoutProduct.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/PushoutProduct.lean#L74-L107).
The regular pairing is defined in
[`UnionProd.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/UnionProd.lean#L530-L674).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet SSet.modelCategoryQuillen

private theorem leftAnodyneExtensions_of_pairing {X : SSet.{u}} {A : X.Subcomplex}
    (P : A.Pairing) [P.IsRegular]
    (h : ∀ (x : P.II) {d : ℕ} (hd : x.1.dim = d),
      (P.isUniquelyCodimOneFace x).index hd ≠ Fin.last _) :
    leftAnodyneExtensions A.ι := by
  change leftFibrations.llp A.ι
  exact transfiniteCompositionsOfShape_le _ _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ by
      refine (?_ : (_ : MorphismProperty _) ≤ _) _
        (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
      simp only [pushouts_le_iff, coproducts_le_iff]
      rintro _ _ _ ⟨c⟩
      have hc := Fin.lt_last_iff_ne_last.mpr (h c.s rfl)
      intro E B q hq
      exact hq _ (leftHornInclusions.intro c.index hc)⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Cartesian boundary–horn union is left anodyne for a left horn. -/
private theorem leftAnodyneExtensions_unionProd_horn_boundary {m : ℕ} (k : Fin (m + 1)) (n : ℕ) :
    leftAnodyneExtensions (Subcomplex.unionProd.{u} Λ[m + 1, k.castSucc] ∂Δ[n]).ι := by
  let h := prodStdSimplex.pairingCore.{u} k n
  refine leftAnodyneExtensions_of_pairing h.pairing ?_
  intro x
  obtain ⟨s, rfl⟩ := h.equivII.surjective x
  rintro _ rfl
  have hs : h.index s ≠ Fin.last _ := by
    change s.index.castSucc ≠ Fin.last _
    exact Fin.castSucc_ne_last _
  simpa using hs


/-- The comparison of actual simplicial function spaces for a monomorphism
and a left fibration is a left fibration. -/
theorem leftFibrations_internalHomComparison {A B X Y : SSet.{u}}
    {i : A ⟶ B} [Mono i] {p : X ⟶ Y} (hp : leftFibrations p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) : leftFibrations sq₁₃.π := by
  rintro _ _ _ @⟨m, k, hk⟩
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hk)
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i Λ[m + 1, k.castSucc].ι
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  suffices leftAnodyneExtensions sq₁₂.ι from this _ hp
  intro E C q hq
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom Λ[m + 1, k.castSucc].ι q
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
  suffices (monomorphisms SSet.{u}).rlp sq₁₃'.π from this _ inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} _ _), Subcomplex.unionProd.pushoutObjObj_ι]
  exact leftAnodyneExtensions_unionProd_horn_boundary k n _ hq

/-- The Cartesian pushout-product of a monomorphism and a left-anodyne
map is left anodyne (HTT Corollary 2.1.2.7). -/
theorem leftAnodyneExtensions_cartesianPushoutProduct {A B C D : SSet.{u}}
    {i : A ⟶ B} [Mono i] {j : C ⟶ D} (hj : leftAnodyneExtensions j)
    (sq₁₂ : (curriedTensor SSet).PushoutObjObj i j) : leftAnodyneExtensions sq₁₂.ι := by
  intro X Y p hp
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃]
  exact hj _ (leftFibrations_internalHomComparison hp sq₁₃)


/-- The simplicial function-space comparison for a left-anodyne map and a
left fibration lifts against every simplicial monomorphism. -/
theorem rlp_monomorphisms_internalHomComparison_of_leftAnodyne {A B X Y : SSet.{u}}
    {i : A ⟶ B} (hi : leftAnodyneExtensions i) {p : X ⟶ Y} (hp : leftFibrations p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (monomorphisms SSet.{u}).rlp sq₁₃.π := by
  intro C D j hj
  let : Mono j := hj
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃]
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  exact leftAnodyneExtensions_cartesianPushoutProduct hi sq₁₂.flipTensor _ hp

end LeanFormalizations.Quasicategories
