module

public import LeanFormalizations.Quasicategories.CartesianFibrationEquivalence
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import LeanFormalizations.Quasicategories.PointOvercategoryYoneda
public import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
public import LeanFormalizations.Quasicategories.WeakContractibility
public import Mathlib.Data.List.TFAE
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.RightAnodyneSaturation
import Mathlib.Tactic.TFAE

/-!
# Six criteria for final objects

Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 4.3.11.
The right-anodyne point criterion, the actual cylinder mapping fibers,
the two classifications of the overcategory projection, the section
preserving the specified identity, and the boundary criterion all refer
to the same vertex. The section is obtained by lifting against the
right-anodyne point inclusion, as in Proposition 4.3.7.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Cisinski 4.3.11, on the actual point inclusion, slice projection and
mapping spaces with both fixed endpoints. In the last clause (n+1)
ranges over the positive dimensions of the original boundary criterion. -/
theorem finalObjectCriteria_tfae {X : SSet.{u}} [X.Quasicategory] (y : X _⦋0⦌) :
    let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
    let q := leftJoinExtensionsProjection a
    List.TFAE [
      rightAnodyneExtensions a,
      ∀ x : X _⦋0⦌, IsWeaklyContractible (cylinderMappingFiber x y),
      (monomorphisms SSet.{u}).rlp q,
      categoricalEquivalences q,
      ∃ s : X ⟶ _, s ≫ q = 𝟙 X ∧ s.app (op ⦋0⦌) y = pointOvercategoryIdentity y,
      ∀ n (f : (∂Δ[n + 1] : SSet.{u}) ⟶ X),
        f.app (op ⦋0⦌) (boundaryLastVertex n) = y →
        ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ X, ∂Δ[n + 1].ι ≫ g = f] := by
  let a : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
  let q := leftJoinExtensionsProjection a
  have hq : rightFibrations q := rightFibrations_leftJoinExtensionsProjection a
  tfae_have 6 ↔ 3 := isFinal_iff_rlp_leftJoinExtensionsProjection y
  tfae_have 4 ↔ 3 :=
    categoricalEquivalences_iff_rlp_monomorphisms_of_cartesianFibrations q
      (cartesianFibrations_of_rightFibrations q hq)
  tfae_have 6 → 1 := fun h ↦ IsFinal.rightAnodyneExtensions_point h
  tfae_have 1 → 5 := by
    intro ha
    let i : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const (pointOvercategoryIdentity y)
    let sq : CommSq i a q (𝟙 X) :=
      ⟨(pointOvercategoryIdentity_comp_projection y).trans (Category.comp_id a).symm⟩
    have hq' : rightAnodyneExtensions.rlp q := hornFibrations_eq_rlp.2 ▸ hq
    obtain ⟨l⟩ := ((hq' a ha).sq_hasLift sq).exists_lift
    refine ⟨l.l, l.fac_right, ?_⟩
    have h := congrArg (fun k ↦ SSet.yonedaEquiv k) l.fac_left
    simpa only [a, i, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
  tfae_have 5 → 6 := by
    rintro ⟨s, hs, hPoint⟩ n f hf
    have hLast : (f ≫ s).app (op ⦋0⦌) (boundaryLastVertex n) = pointOvercategoryIdentity y := by
      change s.app _ (f.app _ (boundaryLastVertex n)) = _
      rw [hf, hPoint]
    obtain ⟨g, hg⟩ := isFinal_pointOvercategoryIdentity y n (f ≫ s) hLast
    exact ⟨g ≫ q, by rw [← Category.assoc, hg, Category.assoc, hs, Category.comp_id]⟩
  tfae_have 6 ↔ 2 := by
    change IsFinal X y ↔ ∀ x : X _⦋0⦌, IsWeaklyContractible (cylinderMappingFiber x y)
    rw [isFinal_iff_rlp_monomorphisms_rightMappingSpace y]
    refine forall_congr' (fun x ↦ ?_)
    let := rightMappingSpace_kanComplex x y
    let := cylinderMappingFiber_kanComplex x y
    have hi : IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
    exact (isWeaklyContractible_iff_rlp_monomorphisms _).symm.trans
      (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map _ hi)
  tfae_finish

end LeanFormalizations.Quasicategories
