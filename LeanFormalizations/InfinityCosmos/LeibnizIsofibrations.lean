module

public import LeanFormalizations.InfinityCosmos.CoherentEndpointPushoutProduct

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Coherent isomorphism lifting for Leibniz cotensors

The coherent-source pushout-product theorem transposes to coherent-isomorphism
lifting for the Leibniz cotensor of a categorical fibration. With the coherent
source itself as the weight inclusion, the same transposition gives lifting
against all monomorphisms. These are the corresponding clauses of Riehl–Verity,
*Elements of ∞-Category Theory*, Proposition D.5.2, with the repository's
categorical-fibration hypothesis.

For a quasicategory isofibration, the same adjunction reduces coherent-source
lifting to weights that are simplex boundary inclusions. The zero-dimensional
case uses the initial boundary and the terminal zero-simplex. This reduction
adapts Brendan Murphy's [Apache-2.0 Atoms `FunctionSpace.lean`](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/FunctionSpace.lean#L364-L404)
at `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalClosed CategoryTheory.MonoidalCategory
open scoped Simplicial

universe u

namespace SSet

private theorem hasLiftingProperty_leibnizCotensor_comm {A B K L X Y : SSet.{u}}
    (v : A ⟶ B) (i : K ⟶ L) (p : X ⟶ Y)
    (sq : internalHom.PullbackObjObj i p) (rev : internalHom.PullbackObjObj v p) :
    HasLiftingProperty v sq.π ↔ HasLiftingProperty i rev.π := by
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i v
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod,
    HasLiftingProperty.iff_of_arrow_iso_left
      (show Arrow.mk prod.ι ≅ Arrow.mk prod.flipTensor.ι from Arrow.isoMk (Iso.refl _) (β_ _ _)),
    internalHomAdjunction₂.hasLiftingProperty_iff _ rev]

private def stdSimplexZeroTensorIso (K : SSet.{u}) : (Δ[0] : SSet.{u}) ⊗ K ≅ K where
  hom := CartesianMonoidalCategory.snd _ _
  inv := CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K)
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by simp)

/-- The degree-zero boundary cotensor inherits coherent-source lifting from the original map. -/
theorem hasLiftingProperty_coherentSource_leibnizCotensor_boundaryZero {X Y : SSet.{u}}
    {p : X ⟶ Y} (hp : HasLiftingProperty coherentIso.sourceInclusion.{u} p)
    (sq : internalHom.PullbackObjObj (boundary.{u} 0).ι p) :
    HasLiftingProperty coherentIso.sourceInclusion.{u} sq.π := by
  have initialBoundary : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let prod := Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet.{u})
    (boundary.{u} 0).ι coherentIso.sourceInclusion.{u} initialBoundary
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod]
  let e : Arrow.mk prod.ι ≅ Arrow.mk coherentIso.sourceInclusion.{u} :=
    Arrow.isoMk (stdSimplexZeroTensorIso _) (stdSimplexZeroTensorIso _)
      (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left e p).2 hp

/-- For an isofibration, testing coherent-source lifting on the positive-dimensional
boundary cotensors suffices for the Leibniz cotensor along any simplicial monomorphism. -/
theorem quasicategoryIsofibrations_leibnizCotensor_of_positive_boundary {X Y K L : SSet.{u}}
    {p : X ⟶ Y} (hp : quasicategoryIsofibrations p)
    (h : ∀ n : ℕ, HasLiftingProperty coherentIso.sourceInclusion.{u}
      (Functor.PullbackObjObj.ofHasPullback internalHom (boundary.{u} (n + 1)).ι p).π)
    {i : K ⟶ L} [Mono i] (sq : internalHom.PullbackObjObj i p) :
    quasicategoryIsofibrations sq.π := by
  obtain ⟨hpInner, hpIso⟩ := (quasicategoryIsofibrations_iff p).1 hp
  let : InnerFibration p := hpInner
  refine (quasicategoryIsofibrations_iff sq.π).2 ⟨innerFibration_pullbackObjObjπ sq, ?_⟩
  let v := coherentIso.sourceInclusion.{u}
  let rev := Functor.PullbackObjObj.ofHasPullback internalHom v p
  apply (hasLiftingProperty_leibnizCotensor_comm v i p sq rev).2
  suffices hMono : (monomorphisms SSet).rlp rev.π from hMono _ inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  let boundarySquare := Functor.PullbackObjObj.ofHasPullback internalHom (boundary.{u} n).ι p
  apply (hasLiftingProperty_leibnizCotensor_comm v (boundary n).ι p boundarySquare rev).1
  cases n with
  | zero => exact hasLiftingProperty_coherentSource_leibnizCotensor_boundaryZero hpIso boundarySquare
  | succ n => exact h n

/-- The Leibniz cotensor of a categorical fibration along a simplicial
monomorphism satisfies the coherent-isomorphism lifting criterion. -/
theorem quasicategoryIsofibrations_leibnizCotensor_of_categoricalFibration
    {K L E B : SSet.{u}} {i : K ⟶ L} [Mono i] {p : E ⟶ B}
    (hp : categoricalFibrations p) (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    quasicategoryIsofibrations sq.π := by
  have : InnerFibration p :=
    ((quasicategoryIsofibrations_iff p).1
      (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  refine (quasicategoryIsofibrations_iff sq.π).2 ⟨innerFibration_pullbackObjObjπ sq, ?_⟩
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i
    coherentIso.sourceInclusion.{u}
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod]
  exact hp prod.ι (categoricalAnodyneExtensions_coherentSource_pushoutProduct prod)

/-- Cotensoring a categorical fibration along the inclusion of the coherent
source vertex gives a simplicial trivial fibration. -/
theorem rlp_monomorphisms_leibnizCotensor_coherentSource_of_categoricalFibration
    {E B : SSet.{u}} {p : E ⟶ B} (hp : categoricalFibrations p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj coherentIso.sourceInclusion.{u} p) :
    (monomorphisms SSet).rlp sq.π := by
  intro X Y j hj
  let : Mono j := hj
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet)
    coherentIso.sourceInclusion.{u} j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod]
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk prod.ι ≅ Arrow.mk prod.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  exact hp prod.flipTensor.ι (categoricalAnodyneExtensions_coherentSource_pushoutProduct _)

-- Restrict coherent interval maps along the two endpoints of a simplex.
example : quasicategoryIsofibrations
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (boundary.{u} 1).ι
      (terminal.from coherentIso.{u})).π := by
  apply quasicategoryIsofibrations_leibnizCotensor_of_categoricalFibration
  intro X Y j hj
  exact coherentIso.rlp_terminal_from j hj.1

-- The empty boundary lifts against the coherent source under the terminal projection.
example : HasLiftingProperty coherentIso.sourceInclusion.{u}
    (Functor.PullbackObjObj.ofHasPullback internalHom (boundary.{u} 0).ι
      (terminal.from coherentIso.{u})).π :=
  hasLiftingProperty_coherentSource_leibnizCotensor_boundaryZero
    (coherentIso.rlp_terminal_from _ (stdSimplex.isTerminalObj₀.mono_from _)) _

-- Use the coherent interval itself as the target weight of the cotensor.
example : quasicategoryIsofibrations
    (Functor.PullbackObjObj.ofHasPullback internalHom coherentIso.sourceInclusion.{u}
      (terminal.from coherentIso.{u})).π := by
  let : Mono coherentIso.sourceInclusion.{u} := stdSimplex.isTerminalObj₀.mono_from _
  have hp : categoricalFibrations (terminal.from coherentIso.{u}) := by
    intro X Y j hj
    exact coherentIso.rlp_terminal_from j hj.1
  apply quasicategoryIsofibrations_leibnizCotensor_of_positive_boundary
    (quasicategoryIsofibrations_terminal_from coherentIso)
  intro n
  exact ((quasicategoryIsofibrations_iff _).1
    (quasicategoryIsofibrations_leibnizCotensor_of_categoricalFibration hp _)).2

end SSet
