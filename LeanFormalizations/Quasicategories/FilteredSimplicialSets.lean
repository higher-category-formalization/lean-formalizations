module

public import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
public import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# Filteredness of arbitrary simplicial sets

HTT Remark 5.3.1.13 defines κ-filteredness by a categorical equivalence to a
κ-filtered quasicategory. The inner-horn replacement computes this predicate,
so every categorical equivalence to a quasicategory gives the same answer.
-/

@[expose] public section

open CategoryTheory SSet

universe u v

namespace LeanFormalizations.Quasicategories

/-- A simplicial set is `κ`-filtered when it admits a categorical equivalence
into a `κ`-filtered quasicategory (HTT Remark 5.3.1.13). -/
def IsKappaFilteredSimplicialSet (X : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∃ (C : SSet.{u}) (f : X ⟶ C), categoricalEquivalences f ∧ IsKappaFiltered C κ

private theorem isKappaFiltered_replacement_iff_of_categoricalEquivalence {X C : SSet.{u}}
    [C.Quasicategory] {κ : Cardinal.{v}} {f : X ⟶ C} (hf : categoricalEquivalences f) :
    IsKappaFiltered (quasicategoryReplacement.obj X) κ ↔ IsKappaFiltered C κ :=
  (isKappaFiltered_iff_of_categoricalEquivalence
    ((categoricalEquivalences_quasicategoryReplacement_map_iff f).2 hf)).trans
      (isKappaFiltered_iff_of_categoricalEquivalence (C := C)
        (innerAnodyneExtensions_quasicategoryReplacementUnit C).categoricalEquivalence).symm

/-- The chosen inner-horn replacement computes filteredness of an arbitrary
simplicial set. -/
theorem isKappaFilteredSimplicialSet_iff_quasicategoryReplacement (X : SSet.{u})
    (κ : Cardinal.{v}) :
    IsKappaFilteredSimplicialSet X κ ↔ IsKappaFiltered (quasicategoryReplacement.obj X) κ := by
  constructor
  · rintro ⟨C, f, hf, hC⟩
    have : C.Quasicategory := hC.quasicategory
    exact (isKappaFiltered_replacement_iff_of_categoricalEquivalence hf).2 hC
  · intro h
    exact ⟨quasicategoryReplacement.obj X, quasicategoryReplacementUnit.app X,
      (innerAnodyneExtensions_quasicategoryReplacementUnit X).categoricalEquivalence, h⟩

/-- Every categorical equivalence to a quasicategory identifies the
simplicial-set predicate with filteredness of that target. -/
theorem isKappaFilteredSimplicialSet_iff_of_categoricalEquivalence {X C : SSet.{u}}
    [C.Quasicategory] {κ : Cardinal.{v}} {f : X ⟶ C} (hf : categoricalEquivalences f) :
    IsKappaFilteredSimplicialSet X κ ↔ IsKappaFiltered C κ :=
  (isKappaFilteredSimplicialSet_iff_quasicategoryReplacement X κ).trans
    (isKappaFiltered_replacement_iff_of_categoricalEquivalence hf)

end LeanFormalizations.Quasicategories
