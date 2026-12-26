module

import LeanFormalizations.CategoryTheory.OrdinaryHomLeibniz

open CategoryTheory CategoryTheory.Limits

namespace LeanFormalizations.OrdinaryHomLeibniz

private abbrev emptyToBool : Empty ⟶ Bool := TypeCat.ofHom Empty.elim
private abbrev boolToUnit : Bool ⟶ Unit := TypeCat.ofHom fun _ => ()
private abbrev emptyToUnit : Empty ⟶ Unit := TypeCat.ofHom Empty.elim
private abbrev constantFalse : Bool ⟶ Bool := TypeCat.ofHom fun _ => false

private def positiveSquare : SquareObj emptyToBool boolToUnit :=
  ⟨(emptyToBool, boolToUnit), rfl⟩

private theorem identity_fiber :
    compareFn emptyToBool boolToUnit (𝟙 Bool) = positiveSquare := by
  apply Subtype.ext
  exact Prod.ext (Category.comp_id _) (Category.id_comp _)

private theorem constant_fiber :
    compareFn emptyToBool boolToUnit constantFalse = positiveSquare := by
  apply Subtype.ext
  apply Prod.ext
  · ext x
    exact Empty.elim x
  · ext x

private theorem different_lifts : constantFalse ≠ 𝟙 Bool := by
  intro h
  have h' := congrArg (fun f : Bool ⟶ Bool => f true) h
  change false = true at h'
  cases h'

private theorem positive_epi : Epi (comparison emptyToBool boolToUnit) := by
  apply (epi_iff_lifting _ _).2
  refine ⟨?_⟩
  intro _ _ _
  exact CommSq.HasLift.mk'
    { l := 𝟙 Bool
      fac_left := by
        ext x
        exact Empty.elim x
      fac_right := by
        ext x }

private def negativeSquare : SquareObj emptyToUnit emptyToUnit :=
  ⟨(𝟙 Empty, 𝟙 Unit), by
    change 𝟙 Empty ≫ emptyToUnit = emptyToUnit ≫ 𝟙 Unit
    rw [Category.id_comp, Category.comp_id]⟩

private theorem negative_not_epi : ¬ Epi (comparison emptyToUnit emptyToUnit) := by
  intro h
  have hs : Function.Surjective (compareFn emptyToUnit emptyToUnit) :=
    (CategoryTheory.ofHom_epi_iff_surjective _).1 h
  obtain ⟨d, _⟩ := hs negativeSquare
  exact Empty.elim (d ())

#check Limits.Types.PullbackObj
#check Limits.Types.pullbackLimitCone
#check CategoryTheory.Arrow.hasLiftingProperty_iff
#check CategoryTheory.CommSq.LiftStruct
#check CategoryTheory.CommSq.HasLift.iff
#check CategoryTheory.ofHom_epi_iff_surjective
#check CategoryTheory.MorphismProperty.hasLiftingProperty_of_wfs

#check LeanFormalizations.OrdinaryHomLeibniz.actualPullback
#check LeanFormalizations.OrdinaryHomLeibniz.coordinates
#check LeanFormalizations.OrdinaryHomLeibniz.squaresEquiv
#check LeanFormalizations.OrdinaryHomLeibniz.fiberEquiv
#check LeanFormalizations.OrdinaryHomLeibniz.epi_iff_lifting
#check LeanFormalizations.OrdinaryHomLeibniz.epi_of_wfs

#print axioms actualPullback
#print axioms coordinates
#print axioms squaresEquiv
#print axioms fiberEquiv
#print axioms epi_iff_lifting
#print axioms epi_of_wfs
#print axioms identity_fiber
#print axioms constant_fiber
#print axioms different_lifts
#print axioms positive_epi
#print axioms negative_not_epi

end LeanFormalizations.OrdinaryHomLeibniz
