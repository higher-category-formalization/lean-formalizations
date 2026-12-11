module

public import LeanFormalizations.Quasicategories.OvercategoryOpposite
public import LeanFormalizations.Quasicategories.RepresentableLimitCones

/-!
# A colimit cocone in the opposite

The actual opposite slice comparison carries a chosen colimit cocone
to a limit cone of the opposite diagram. Its apex is the opposite of
the apex of the original cocone.

See Lurie, *Higher Topos Theory*, Proposition 1.2.9.2, Remark 1.2.9.5,
Definition 1.2.12.3 and Definition 1.2.13.4, and Cnossen,
*Stable Homotopy Theory and Higher Algebra*, Definition 1.7.1.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {K X : SSet.{u}}

/-- The actual apex vertex of a chosen cocone. -/
def colimitCoconeApex (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) : X _⦋0⦌ :=
  (joinExtensionsProjection p).app (op ⦋0⦌) c

/-- View the specified cocone as a cone of the opposite diagram. -/
def oppositeConeOfCocone (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    (leftJoinExtensions (SSet.opFunctor.map p)) _⦋0⦌ :=
  (joinExtensionsOpIso p).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)

/-- A colimit cocone gives a limit cone in the opposite. -/
theorem isLimitCone_oppositeConeOfCocone {p : K ⟶ X} {c : (joinExtensions p) _⦋0⦌}
    (hc : IsColimitCocone p c) :
    IsLimitCone (SSet.opFunctor.map p) (oppositeConeOfCocone p c) :=
  IsFinal.map_iso hc (joinExtensionsOpIso p)

/-- The opposite cone has the opposite vertex of the actual cocone apex. -/
theorem limitConeApex_oppositeConeOfCocone (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    limitConeApex (SSet.opFunctor.map p) (oppositeConeOfCocone p c) =
      SSet.opObjEquiv.symm (colimitCoconeApex p c) := by
  rw [limitConeApex_eq_projection]
  change (leftJoinExtensionsProjection (SSet.opFunctor.map p)).app (op ⦋0⦌)
      ((joinExtensionsOpIso p).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)) =
    SSet.opObjEquiv.symm ((joinExtensionsProjection p).app (op ⦋0⦌) c)
  have h := ConcreteCategory.congr_hom
    (congr_app (joinExtensionsOpIso_projection p) (op ⦋0⦌)) (SSet.opObjEquiv.symm c)
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.opFunctor_map,
    Equiv.apply_symm_apply] using h

end

end LeanFormalizations.Quasicategories
