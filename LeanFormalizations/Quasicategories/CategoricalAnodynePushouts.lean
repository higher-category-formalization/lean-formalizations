module

public import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
public import LeanFormalizations.Quasicategories.EquivalenceCoreIsoClasses
public import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
public import LeanFormalizations.Quasicategories.InternalHomPushout

import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Pushouts of categorical anodyne extensions

Under every quasicategory test, the actual restriction along a categorical
anodyne map induces a trivial Kan fibration on equivalence cores. Mapping out
of a pushout gives the corresponding pullback, so the new restriction retains
the lifting property and induces a bijection on ambient isomorphism classes.
This supplies a gluing step for HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty

universe u

namespace SSet

open LeanFormalizations.Quasicategories

/-- The cobase change of a categorical anodyne simplicial map is categorical anodyne. -/
theorem categoricalAnodyneExtensions_of_isPushout {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout f g i j) (hf : categoricalAnodyneExtensions f) :
    categoricalAnodyneExtensions j := by
  refine ⟨(monomorphisms SSet.{u}).of_isPushout h.flip hf.1, ?_⟩
  intro Q _
  let : Mono f := hf.1
  have hIso := quasicategoryIsofibrations_pre_of_mono f Q
  have hcore := isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (isPullback_pre_of_isPushout h Q).flip hIso
  have hLift := rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences hIso
    ((categoricalEquivalences_iff_pre f).1 hf.2 Q)
  exact bijective_hoIsoClasses_of_rlp_equivalenceCoreMap
    ((monomorphisms SSet.{u}).rlp.of_isPullback hcore.flip hLift)

/-- Categorical anodyne extensions are stable under simplicial cobase change. -/
instance categoricalAnodyneExtensions_stableUnderCobaseChange :
    categoricalAnodyneExtensions.{u}.IsStableUnderCobaseChange where
  of_isPushout h hf := categoricalAnodyneExtensions_of_isPushout h.flip hf

end SSet
