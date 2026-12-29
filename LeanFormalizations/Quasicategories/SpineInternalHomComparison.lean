module

public import LeanFormalizations.Quasicategories.FiniteSpineInnerAnodyne
public import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

import LeanFormalizations.Quasicategories.InnerAnodyneRestriction

/-!
# The spine restriction comparison

Cisinski, Corollary 3.7.6. The actual relative spine restriction is the
Leibniz cotensor of the spine inclusion and the given isofibration. Inner
anodyneness of the spine implies that this comparison and the ordinary
restriction into a quasicategory lift against every monomorphism.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.SimplexCoordinate

/-- The canonical comparison has restriction and postcomposition as its two legs. -/
noncomputable def spineIhomComparison (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y) :
    (ihom (Δ[n + 2] : SSet.{u})).obj X ⟶
      pullback ((ihom (spineSubcomplex.{u} (n + 2) : SSet.{u})).map p)
        ((pre (spineSubcomplex.{u} (n + 2)).ι).app Y) :=
  (Functor.PullbackObjObj.ofHasPullback internalHom (spineSubcomplex.{u} (n + 2)).ι p).π

/-- The first pullback leg of the comparison is the actual spine restriction. -/
@[reassoc (attr := simp)]
theorem spineIhomComparison_fst (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y) :
    spineIhomComparison n p ≫
      pullback.fst ((ihom (spineSubcomplex.{u} (n + 2) : SSet.{u})).map p)
        ((pre (spineSubcomplex.{u} (n + 2)).ι).app Y) =
      (pre (spineSubcomplex.{u} (n + 2)).ι).app X :=
  (Functor.PullbackObjObj.ofHasPullback internalHom (spineSubcomplex.{u} (n + 2)).ι p).π_fst

/-- The second pullback leg of the comparison is the actual postcomposition. -/
@[reassoc (attr := simp)]
theorem spineIhomComparison_snd (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y) :
    spineIhomComparison n p ≫
      pullback.snd ((ihom (spineSubcomplex.{u} (n + 2) : SSet.{u})).map p)
        ((pre (spineSubcomplex.{u} (n + 2)).ι).app Y) =
      (ihom (Δ[n + 2] : SSet.{u})).map p :=
  (Functor.PullbackObjObj.ofHasPullback internalHom (spineSubcomplex.{u} (n + 2)).ι p).π_snd

/-- The relative comparison for a quasicategory isofibration is a trivial
fibration, characterized by lifting against all simplicial monomorphisms. -/
theorem rlp_monomorphisms_spineIhomComparison (n : ℕ) {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ Y} (hp : quasicategoryIsofibrations p) :
    (monomorphisms SSet.{u}).rlp (spineIhomComparison n p) := by
  let : InnerFibration p := ((quasicategoryIsofibrations_iff p).1 hp).1
  exact (innerAnodyneExtensions_spineSubcomplex n).rlp_pullbackObjObjπ
    (Functor.PullbackObjObj.ofHasPullback internalHom (spineSubcomplex.{u} (n + 2)).ι p)

/-- Restriction from a simplex to its spine into a quasicategory is a trivial fibration. -/
theorem rlp_monomorphisms_pre_spineSubcomplex (n : ℕ) (X : SSet.{u}) [X.Quasicategory] :
    (monomorphisms SSet.{u}).rlp ((pre (spineSubcomplex.{u} (n + 2)).ι).app X) :=
  (innerAnodyneExtensions_spineSubcomplex n).rlp_pre

end LeanFormalizations.Quasicategories.SimplexCoordinate
