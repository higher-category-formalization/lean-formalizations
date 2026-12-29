module

public import LeanFormalizations.Quasicategories.FunctionSpaceEquivalenceCore
public import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
public import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# The core under vertex-surjective restriction

The equivalence core of an internal Hom is the preimage of the core under
restriction along a map that is surjective on vertices. The resulting square
uses the actual internal Hom restriction and actual core inclusions.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Restriction along a map surjective on vertices detects membership in the
equivalence core of an internal Hom. -/
theorem preimage_equivalenceCore_ihom_pre_of_surjective_vertices {A B X : SSet.{u}}
    [X.Quasicategory] (i : A ⟶ B) (hi : Function.Surjective (i.app (op ⦋0⦌))) :
    (equivalenceCore ((ihom A).obj X)).preimage ((pre i).app X) =
      equivalenceCore ((ihom B).obj X) := by
  rw [equivalenceCore_ihom_eq_iInf_evaluation_preimage A X,
    equivalenceCore_ihom_eq_iInf_evaluation_preimage B X, Subcomplex.preimage_iInf]
  simp_rw [← Subcomplex.preimage_comp, PointwiseIsomorphisms.evaluation_precomposition]
  apply le_antisymm
  · apply le_iInf
    intro b
    obtain ⟨a, rfl⟩ := hi b
    exact iInf_le _ a
  · exact le_iInf (fun a ↦ iInf_le _ (i.app (op ⦋0⦌) a))

/-- The actual restriction square on equivalence cores is a pullback when
the restricting map is surjective on vertices. -/
theorem isPullback_equivalenceCore_ihom_pre_of_surjective_vertices {A B X : SSet.{u}}
    [X.Quasicategory] (i : A ⟶ B) (hi : Function.Surjective (i.app (op ⦋0⦌))) :
    IsPullback (equivalenceCore ((ihom B).obj X)).ι (equivalenceCoreMap ((pre i).app X))
      ((pre i).app X) (equivalenceCore ((ihom A).obj X)).ι := by
  let D := equivalenceCore ((ihom A).obj X)
  let E := equivalenceCore ((ihom B).obj X)
  let p := (pre i).app X
  have hEq : D.preimage p = E := preimage_equivalenceCore_ihom_pre_of_surjective_vertices i hi
  let e : (E : SSet.{u}) ≅ (D.preimage p : SSet.{u}) := Subcomplex.eqToIso hEq.symm
  have hι : e.hom ≫ (D.preimage p).ι = E.ι := Subcomplex.homOfLE_ι hEq.symm.le
  have hres : e.hom ≫ D.fromPreimage p = equivalenceCoreMap p := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc, Subcomplex.fromPreimage_ι, ← Category.assoc, hι, equivalenceCoreMap_ι]
  refine (D.isPullback_fromPreimage p).flip.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.comp_id] using hι
  · simpa only [Iso.refl_hom, Category.comp_id] using hres
  · simp [p]
  · simp [D]

end LeanFormalizations.Quasicategories
