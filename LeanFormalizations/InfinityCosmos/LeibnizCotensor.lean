module

public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Leibniz cotensors of simplicial trivial fibrations

The two-variable lifting adjunction identifies the lifts against a Leibniz
cotensor with lifts against a pushout-product. Pushout-products of simplicial
monomorphisms are inclusions of unions of subcomplexes up to isomorphism.
This proves the simplicial case of Riehl–Verity, *Elements of ∞-Category Theory*,
Proposition 1.1.29 and Lemma 1.2.14.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Simplicial

universe u

namespace SSet

/-- The pushout-product of two monomorphisms identifies with the inclusion
of the union-product of their ranges. -/
noncomputable def pushoutProductRangeIso {K L X Y : SSet.{u}}
    {i : K ⟶ L} {j : X ⟶ Y} [Mono i] [Mono j]
    (sq : (curriedTensor SSet).PushoutObjObj i j) :
    Arrow.mk sq.ι ≅ Arrow.mk ((Subcomplex.range i).unionProd (Subcomplex.range j)).ι := by
  let ei : Arrow.mk i ≅ Arrow.mk (Subcomplex.range i).ι :=
    Arrow.isoMk (asIso (Subcomplex.toRange i)) (Iso.refl _) (by simp)
  let ej : Arrow.mk j ≅ Arrow.mk (Subcomplex.range j).ι :=
    Arrow.isoMk (asIso (Subcomplex.toRange j)) (Iso.refl _) (by simp)
  let mid := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) (Subcomplex.range i).ι j
  let target := Subcomplex.unionProd.pushoutObjObj (Subcomplex.range i) (Subcomplex.range j)
  let eLeft : Arrow.mk sq.ι ≅ Arrow.mk mid.ι :=
    Functor.PushoutObjObj.ι_iso_of_iso_left (f₂ := Arrow.mk j) sq mid ei
  let eRight : Arrow.mk mid.ι ≅ Arrow.mk target.ι :=
    Functor.PushoutObjObj.ι_iso_of_iso_right (f₁ := Arrow.mk (Subcomplex.range i).ι) mid target ej
  simpa only [target, Subcomplex.unionProd.pushoutObjObj_ι] using! eLeft ≪≫ eRight

/-- The pushout-product of two simplicial monomorphisms is a monomorphism. -/
theorem mono_pushoutProduct {K L X Y : SSet.{u}}
    {i : K ⟶ L} {j : X ⟶ Y} [Mono i] [Mono j]
    (sq : (curriedTensor SSet).PushoutObjObj i j) : Mono sq.ι :=
  ((monomorphisms SSet).arrow_mk_iso_iff (pushoutProductRangeIso sq)).2
    (inferInstanceAs (Mono (Subfunctor.ι _)))

/-- A simplicial trivial fibration remains trivial after Leibniz cotensoring
with a simplicial monomorphism. -/
theorem rlp_monomorphisms_leibnizCotensor {K L E B : SSet.{u}}
    {i : K ⟶ L} [Mono i] {p : E ⟶ B} (hp : (monomorphisms SSet).rlp p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (monomorphisms SSet).rlp sq.π := by
  intro X Y j hj
  let : Mono j := hj
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod]
  exact hp prod.ι (mono_pushoutProduct prod)

-- The weight has two boundary vertices and the source has a nonidentity coherent isomorphism.
example : (monomorphisms SSet.{u}).rlp
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (boundary.{u} 1).ι
      (terminal.from coherentIso.{u})).π :=
  rlp_monomorphisms_leibnizCotensor (i := (boundary.{u} 1).ι) coherentIso.rlp_terminal_from _

end SSet
