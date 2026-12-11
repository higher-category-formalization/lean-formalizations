module

public import LeanFormalizations.Quasicategories.OvercategoryOpposite
public import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
public import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Right fibrations of arbitrary simplicial overcategories

The overcategory projection is a right fibration by opposite duality
from the undercategory case in HTT Corollary 2.1.2.2. Its quasicategory
consequence is the first assertion of HTT Proposition 1.2.9.3.
-/

public section

open CategoryTheory

universe u

namespace LeanFormalizations.Quasicategories

/-- The overcategory of any simplicial diagram in a quasicategory
projects by a right fibration. -/
theorem rightFibrations_leftJoinExtensionsProjection {K C : SSet.{u}} [SSet.Quasicategory C]
    (p : K ⟶ C) : rightFibrations (leftJoinExtensionsProjection p) := by
  let : SSet.Quasicategory C.op := quasicategory_op
  let f := leftJoinExtensionsProjection p
  let g := joinExtensionsProjection (SSet.opFunctor.map p)
  let e : Arrow.mk (SSet.opFunctor.map f) ≅ Arrow.mk g :=
    Arrow.isoMk (leftJoinExtensionsOpIso p) (Iso.refl _) (by
      change (leftJoinExtensionsOpIso p).hom ≫ g = SSet.opFunctor.map f ≫ 𝟙 C.op
      exact (leftJoinExtensionsOpIso_projection p).trans (Category.comp_id _).symm)
  exact (rightFibrations_iff_op_leftFibrations f).2
    ((MorphismProperty.arrow_mk_iso_iff leftFibrations e).2
      (leftFibrations_joinExtensionsProjection (SSet.opFunctor.map p)))

/-- The overcategory of any simplicial diagram in a quasicategory is a quasicategory. -/
theorem quasicategory_leftJoinExtensions {K C : SSet.{u}} [SSet.Quasicategory C]
    (p : K ⟶ C) : SSet.Quasicategory (leftJoinExtensions p) := by
  have : SSet.InnerFibration (leftJoinExtensionsProjection p) :=
    ⟨rightFibrations_le_innerFibrations _ (rightFibrations_leftJoinExtensionsProjection p)⟩
  exact SSet.quasicategory_of_innerFibration (leftJoinExtensionsProjection p)

end LeanFormalizations.Quasicategories
