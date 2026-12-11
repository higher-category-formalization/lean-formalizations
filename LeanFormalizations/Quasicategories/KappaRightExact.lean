module

public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import LeanFormalizations.Quasicategories.PointOvercategoryFinal

import LeanFormalizations.Quasicategories.FinalVertexFilteredness
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# κ-right exact functors

The test for κ-right exactness pulls back each right fibration whose
domain is κ-filtered (HTT Definition 5.3.2.1). Right fibrations are stable
under base change, so pullback pasting proves closure under composition
(HTT Proposition 5.3.2.4(1)).

Every point overcategory supplies one of these tests. Its projection is a
right fibration and its final identity gives filteredness at every regular
cardinal (the forward implication of HTT Proposition 5.3.2.5).
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- A functor is `κ`-right exact when every pullback along a right fibration
with `κ`-filtered domain is `κ`-filtered (HTT Definition 5.3.2.1). -/
structure IsKappaRightExact {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{v}) : Prop where
  sourceQuasicategory : C.Quasicategory
  targetQuasicategory : D.Quasicategory
  isRegular : κ.IsRegular
  baseChange {E : SSet.{u}} (p : E ⟶ D) (hp : rightFibrations p) (hE : IsKappaFiltered E κ) :
    IsKappaFiltered (pullback f p) κ

/-- Right exactness is `ℵ₀`-right exactness (HTT Definition 5.3.2.1). -/
abbrev IsRightExact {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  IsKappaRightExact f Cardinal.aleph0.{u}

/-- The composition of two `κ`-right exact functors is `κ`-right exact
(HTT Proposition 5.3.2.4(1)). -/
theorem IsKappaRightExact.comp {C D E : SSet.{u}} {κ : Cardinal.{v}}
    {f : C ⟶ D} {g : D ⟶ E} (hf : IsKappaRightExact f κ) (hg : IsKappaRightExact g κ) :
    IsKappaRightExact (f ≫ g) κ where
  sourceQuasicategory := hf.sourceQuasicategory
  targetQuasicategory := hg.targetQuasicategory
  isRegular := hf.isRegular
  baseChange p hp hP := by
    have hpb := hg.baseChange p hp hP
    have hproj := rightFibrations.pullback_fst g p hp
    exact (isKappaFiltered_iff_of_iso (pullbackRightPullbackFstIso g p f) κ).mp
      (hf.baseChange (pullback.fst g p) hproj hpb)

/-- A simplicial isomorphism between quasicategories is `κ`-right exact.
This is the simplicial isomorphism case of HTT Proposition 5.3.2.4(2). -/
theorem isKappaRightExact_of_isIso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (f : C ⟶ D) [IsIso f] :
    IsKappaRightExact f κ where
  sourceQuasicategory := inferInstance
  targetQuasicategory := inferInstance
  isRegular := hκ
  baseChange p _ hP := by
    have : IsIso (pullback.snd f p) := (IsPullback.of_hasPullback f p).isIso_snd_of_isIso
    exact (isKappaFiltered_iff_of_iso (asIso (pullback.snd f p)) κ).mpr hP

/-- Each point overcategory is `κ`-filtered at every regular cardinal,
with the identity as its final vertex. -/
theorem isKappaFiltered_pointOvercategory {D : SSet.{u}} [D.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (y : D _⦋0⦌) :
    IsKappaFiltered (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) κ := by
  let p : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  have : SSet.Quasicategory (leftJoinExtensions p) := quasicategory_leftJoinExtensions p
  exact isKappaFiltered_of_isFinal hκ (pointOvercategoryIdentity y)
    (isFinal_pointOvercategoryIdentity y)

/-- A `κ`-right exact map has `κ`-filtered pullback along the projection
of each point overcategory (HTT Proposition 5.3.2.5, (1) implies (2)). -/
theorem IsKappaRightExact.pointOvercategoryPullback {C D : SSet.{u}} {κ : Cardinal.{v}}
    {f : C ⟶ D} (hf : IsKappaRightExact f κ) (y : D _⦋0⦌) :
    IsKappaFiltered
      (pullback f (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))) κ := by
  have : D.Quasicategory := hf.targetQuasicategory
  let p : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  exact hf.baseChange (leftJoinExtensionsProjection p) (rightFibrations_leftJoinExtensionsProjection p)
    (isKappaFiltered_pointOvercategory hf.isRegular y)

end LeanFormalizations.Quasicategories
