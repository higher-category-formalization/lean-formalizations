module

public import LeanFormalizations.Quasicategories.KappaLeftExact

import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.PointUndercategoryLeftFibration

/-!
# Point undercategories and κ-left exactness

In the dual theory of HTT Remark 5.3.2.2, each point undercategory
provides a test for κ-left exactness. Its opposite is the overcategory
of the opposite vertex, which is κ-filtered by its final identity.
Pullback along the actual undercategory projection gives the dual of the
forward implication in HTT Proposition 5.3.2.5.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- Every point undercategory of a quasicategory is `κ`-cofiltered for regular `κ`. -/
theorem isKappaCofiltered_pointUndercategory {D : SSet.{u}} [D.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (y : D _⦋0⦌) :
    IsKappaCofiltered (joinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) κ := by
  have : D.op.Quasicategory := quasicategory_op
  exact (isKappaFiltered_iff_of_iso (oppositePointUndercategoryIso y) κ).2
    (isKappaFiltered_pointOvercategory hκ (SSet.opObjEquiv.symm y))

/-- A `κ`-left exact map has `κ`-cofiltered pullback along the projection
of each point undercategory. -/
theorem IsKappaLeftExact.pointUndercategoryPullback {C D : SSet.{u}} {κ : Cardinal.{v}}
    {f : C ⟶ D} (hf : IsKappaLeftExact f κ) (y : D _⦋0⦌) :
    IsKappaCofiltered
      (pullback f (joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))) κ := by
  have : D.Quasicategory := hf.targetQuasicategory
  let p : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  exact hf.baseChange (joinExtensionsProjection p) (leftFibrations_joinExtensionsProjection_point p)
    (isKappaCofiltered_pointUndercategory hf.isRegular y)

end LeanFormalizations.Quasicategories
