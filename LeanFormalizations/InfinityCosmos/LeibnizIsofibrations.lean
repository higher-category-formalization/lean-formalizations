module

public import LeanFormalizations.InfinityCosmos.CoherentEndpointPushoutProduct

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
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
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalClosed CategoryTheory.MonoidalCategory
open scoped Simplicial

universe u

namespace SSet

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

end SSet
