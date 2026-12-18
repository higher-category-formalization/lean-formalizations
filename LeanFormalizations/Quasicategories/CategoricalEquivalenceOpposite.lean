module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# Categorical equivalences and simplicial opposites

Reversing simplices preserves and reflects categorical equivalences. This is
used when exchanging the two factors in the base change of a bifibration in
[HTT Proposition 2.4.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=159)
(April 9, 2017, printed p. 141).
-/

public section

open CategoryTheory MorphismProperty
open LeanFormalizations.Quasicategories (innerAnodyneExtensions_op rlp_monomorphisms_op_iff)
open scoped Simplicial

universe u

namespace SSet

private theorem categoricalEquivalences_op_of_quasicategory {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f) :
    categoricalEquivalences (opFunctor.map f) := by
  obtain ⟨_, _, s, r, t, hs, ht, hr, htriv⟩ := hf.exists_brownFactorization
  have hr' := categoricalEquivalence_of_rlp_monomorphisms ((rlp_monomorphisms_op_iff r).2 hr)
  have ht' := categoricalEquivalence_of_rlp_monomorphisms ((rlp_monomorphisms_op_iff t).2 htriv)
  have hs' : categoricalEquivalences (opFunctor.map s) := by
    refine categoricalEquivalences.of_postcomp _ _ hr' ?_
    rw [← opFunctor.map_comp, hs, opFunctor.map_id]
    exact categoricalEquivalences.id_mem _
  rw [← ht, opFunctor.map_comp]
  exact categoricalEquivalences.comp_mem _ _ hs' ht'

private theorem categoricalEquivalences_op {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : categoricalEquivalences f) : categoricalEquivalences (opFunctor.map f) := by
  have hX := (innerAnodyneExtensions_op
    (innerAnodyneExtensions_quasicategoryReplacementUnit X)).categoricalEquivalence
  have hY := (innerAnodyneExtensions_op
    (innerAnodyneExtensions_quasicategoryReplacementUnit Y)).categoricalEquivalence
  have hReplacement := categoricalEquivalences_op_of_quasicategory
    ((categoricalEquivalences_quasicategoryReplacement_map_iff f).2 hf)
  have hNat : f ≫ quasicategoryReplacementUnit.app Y =
      quasicategoryReplacementUnit.app X ≫ quasicategoryReplacement.map f :=
    quasicategoryReplacementUnit.naturality f
  refine categoricalEquivalences.of_postcomp (opFunctor.map f) _ hY ?_
  rw [← opFunctor.map_comp, hNat, opFunctor.map_comp]
  exact categoricalEquivalences.comp_mem _ _ hX hReplacement

/-- The actual simplicial opposite preserves and reflects categorical equivalences of arbitrary
simplicial sets. -/
theorem categoricalEquivalences_op_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    categoricalEquivalences (opFunctor.map f) ↔ categoricalEquivalences f := by
  refine ⟨fun hf ↦ ?_, categoricalEquivalences_op⟩
  exact (categoricalEquivalences.arrow_mk_iso_iff
    (Arrow.isoOfNatIso opFunctorCompOpFunctorIso (Arrow.mk f))).1
      (categoricalEquivalences_op hf)

-- The arbitrary-simplicial-set case applies to the walking composable pair before its composite
-- has been filled.
example : categoricalEquivalences (opFunctor.map (horn.{u} 2 1).ι) :=
  (categoricalEquivalences_op_iff _).2
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence

-- The vertex inclusion into the walking isomorphism is a categorical equivalence outside the
-- inner anodyne class.
example : categoricalEquivalences (opFunctor.map coherentIso.sourceInclusion.{u}) ∧
    ¬ innerAnodyneExtensions coherentIso.sourceInclusion.{u} :=
  ⟨(categoricalEquivalences_op_iff _).2 coherentIso.categoricalEquivalence_sourceInclusion,
    coherentIso.not_innerAnodyne_sourceInclusion⟩

end SSet
