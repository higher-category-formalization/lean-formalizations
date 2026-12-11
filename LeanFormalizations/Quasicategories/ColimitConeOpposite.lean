module

public import LeanFormalizations.Quasicategories.OvercategoryOpposite
public import LeanFormalizations.Quasicategories.RepresentableLimitCones

/-!
# A colimit cocone in the opposite

The actual opposite slice comparison carries a chosen colimit cocone
to a limit cone of the opposite diagram. Its apex is the opposite of
the apex of the original cocone. The whole join extension and the
actual inclusions of its diagram and apex are identified as well.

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

/-- The whole cocone diagram specified by a vertex of the actual undercategory. -/
def undercategoryCoconeDiagram (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X :=
  c.right

/-- Restriction of the whole cocone diagram to the fixed factor. -/
theorem simplicialJoinInl_undercategoryCoconeDiagram (p : K ⟶ X)
    (c : (joinExtensions p) _⦋0⦌) :
    simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ undercategoryCoconeDiagram p c = p :=
  Under.w c

/-- Restriction of the whole cocone diagram to the apex is the actual cocone vertex. -/
theorem simplicialJoinInr_undercategoryCoconeDiagram (p : K ⟶ X)
    (c : (joinExtensions p) _⦋0⦌) :
    simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ undercategoryCoconeDiagram p c =
      SSet.const (colimitCoconeApex p c) := by
  rw [← SSet.yonedaEquiv_symm_zero]
  unfold colimitCoconeApex undercategoryCoconeDiagram
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm

/-- The opposite of the whole cocone diagram is the whole diagram of the
opposite cone under the actual opposite join isomorphism. -/
theorem oppositeConeOfCocone_wholeDiagram (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    (oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫
      overcategoryConeDiagram (SSet.opFunctor.map p) (oppositeConeOfCocone p c) =
    SSet.opFunctor.map (undercategoryCoconeDiagram p c) := by
  rw [overcategoryConeDiagram_eq_right, oppositeConeOfCocone, joinExtensionsOpIso_hom_app_right,
    Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  unfold undercategoryCoconeDiagram
  rfl

end

end LeanFormalizations.Quasicategories
