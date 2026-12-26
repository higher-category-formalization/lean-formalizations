module

import LeanFormalizations.Quasicategories.ProductBoundaryFirstVertex
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory MonoidalCategory Opposite
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev A := (Δ[1] : SSet.{0})

private abbrev edge : (Δ[1] : SSet.{0}) ⟶ SSet.coherentIso :=
  SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

private abbrev boundaryInclusion := A ◁ (SSet.boundary 1).ι

private abbrev top := A ◁ ((SSet.boundary 1).ι ≫ edge)

private abbrev projection := fst A SSet.coherentIso.{0}

private abbrev bottom := fst A (Δ[1] : SSet.{0})

-- The base map remembers the walking-arrow parameter, and the two
-- boundary faces take different values in the coherent interval fiber.
example : ∃ l : A ⊗ (Δ[1] : SSet.{0}) ⟶ A ⊗ SSet.coherentIso,
    boundaryInclusion ≫ l = top ∧ l ≫ projection = bottom := by
  let sq : CommSq top boundaryInclusion projection bottom := ⟨by
    change (A ◁ ((SSet.boundary 1).ι ≫ edge)) ≫ fst A _ =
      (A ◁ (SSet.boundary 1).ι) ≫ fst A _
    simp only [CartesianMonoidalCategory.whiskerLeft_fst]⟩
  let P : (A ⊗ SSet.coherentIso.{0}) _⦋0⦌ → Prop := fun x ↦ x.2 = SSet.coherentIso.x₀
  have first (a : A _⦋0⦌) : P (top.app (op ⦋0⦌) (a, boundaryFirstVertex 0)) := by
    rfl
  have lift : sq.HasLift :=
    hasLift_productBoundary_of_firstVertex 0 sq P first (fun d s _ ↦ by
      let := SSet.coherentIso.rlp_cylinder_fst A (SSet.boundary (d + 1)).ι inferInstance
      exact inferInstance)
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

#print axioms LeanFormalizations.Quasicategories.hasLift_productBoundary_of_firstVertex
