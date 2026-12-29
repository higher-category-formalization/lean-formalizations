module

public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The canonical component map for fixed endpoints

Cisinski, Proposition 3.7.2. The component bijection for the fixed-endpoint
cylinder is the map obtained by passing to the nerve of the homotopy
category and evaluating the represented hom there. The two endpoint
identifications are those of the nerve adjunction's triangle identity.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The existing component bijection agrees with the actual fixed-endpoint
map induced by the nerve unit, followed by the ordinary nerve counit. -/
theorem cylinderMappingFiberComponentsEquiv_nerveUnit (X : SSet.{u}) [X.Quasicategory]
    (x y : X _⦋0⦌) (c : π₀ (cylinderMappingFiber x y)) :
    let η : X ⟶ nerve X.HomotopyCategory := nerveAdjunction.unit.app X
    let ε := (nerveAdjunction.counit.app (hoFunctor.obj X)).toFunctor
    let h : mapHomotopyCategory η ⋙ ε = 𝟭 X.HomotopyCategory :=
      congrArg Cat.Hom.toFunctor (nerveAdjunction.left_triangle_components X)
    eqToHom (Functor.congr_obj h.symm (HomotopyCategory.mk x)) ≫
        ε.map (cylinderMappingFiberComponentsEquiv (η.app _ x) (η.app _ y)
          (mapπ₀ (cylinderMappingFiberMap η x y) c)) ≫
        eqToHom (Functor.congr_obj h (HomotopyCategory.mk y)) =
      cylinderMappingFiberComponentsEquiv x y c := by
  intro η ε h
  rw [cylinderMappingFiberComponentsEquiv_naturality η]
  exact (Functor.congr_hom h.symm (cylinderMappingFiberComponentsEquiv x y c)).symm

end LeanFormalizations.Quasicategories
