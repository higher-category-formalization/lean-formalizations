module

import LeanFormalizations.Quasicategories.RepresentableYonedaFibrantReplacement
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev WalkingArrow : SSet.{0} := Δ[1]
private abbrev source : WalkingArrow _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev target : WalkingArrow _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

local instance : WalkingArrow.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  constructor
  intro n i f hi hn
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling hi hn (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

-- Lift the forward arrow to an actual section between representables,
-- and check both original endpoint maps of its image in the cylinder.
example : ∃ f : (Δ[0] : SSet.{0}) ⟶ representableRightMapSpace source target,
    let a := (cylinderMappingFiberHomEquiv source target
      (f ≫ representableRightMapEvaluation source target ≫
        rightMappingSpaceToCylinderFiber source target)).val
    leftCylinderEndpoint 0 Δ[0] ≫ a = SSet.const source ∧
      leftCylinderEndpoint 1 Δ[0] ≫ a = SSet.const target := by
  obtain ⟨v⟩ := (nonempty_rightMappingSpace_stdSimplex_vertices_iff
    (0 : Fin 2) (1 : Fin 2)).2 (by decide)
  obtain ⟨r, _, _⟩ := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_representableRightMapEvaluation source target)
  let f : (Δ[0] : SSet.{0}) ⟶ representableRightMapSpace source target := SSet.const v ≫ r
  exact ⟨f, (cylinderMappingFiberHomEquiv source target
    (f ≫ representableRightMapEvaluation source target ≫
      rightMappingSpaceToCylinderFiber source target)).property⟩

-- Reversing these same two vertices cannot give a section.
example : ¬ Nonempty ((representableRightMapSpace target source) _⦋0⦌) := by
  rintro ⟨s⟩
  have h : Nonempty ((rightMappingSpace target source) _⦋0⦌) :=
    ⟨(representableRightMapEvaluation target source).app (op ⦋0⦌) s⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    ((nonempty_rightMappingSpace_stdSimplex_vertices_iff _ _).1 h)

end LeanFormalizations.Quasicategories
