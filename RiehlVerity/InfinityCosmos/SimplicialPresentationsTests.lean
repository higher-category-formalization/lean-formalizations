module

import RiehlVerity.InfinityCosmos.SimplicialPresentations
import LeanFormalizations.Quasicategories.SimplicialWalkingArrow

open CategoryTheory Opposite LeanFormalizations.SimplicialPresentations
open LeanFormalizations.Quasicategories RightMappingComparison SimplicialWalkingArrow
open scoped Simplicial

namespace LeanFormalizations.SimplicialPresentationsTests

universe u
attribute [local instance] enrichedFunctorCategory

-- Compatibility with the existing small simplicial categories, on arbitrary maps.
private theorem functors {C D : SCat.{u}} (F : C ⟶ D) :
    pack.map (unpack.map F) = F := rfl

attribute [local instance] LeanFormalizations.SimplicialPresentations.enrichedCategory
private theorem roundtrip {C D : Diagram.{0,1}} (F : C ⟶ D) :
    unpack.{0,1}.map (pack.{0,1}.map F) = F := rfl

private theorem forward {K L : SSet.{u}} (f : K ⟶ L)
    (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    (((unpack ⋙ realize).map (enrichedMap f)).app n).toFunctor.map
      (X := source) (Y := target) x = f.app n x := rfl

private theorem restrict (K : SSet.{u}) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) (x : K.obj m) :
    (((unpack ⋙ realize).obj (asSCat K)).map a).toFunctor.map
      (X := source) (Y := target) x = K.map a x := rfl

-- The two faces of the generic forward 1-arrow really do differ.
private theorem endpoints :
    let K : SSet.{0} := Δ[1]
    let x : K _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let C := degrees (asSCat K)
    C.res (SimplexCategory.δ 0).op (x := source) (y := target) x ≠
      C.res (SimplexCategory.δ 1).op (x := source) (y := target) x := by
  dsimp only
  intro h
  have e : (1 : Fin 2) = 0 := congrArg (fun v : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ v 0) h
  exact (by decide : (1 : Fin 2) ≠ 0) e

end LeanFormalizations.SimplicialPresentationsTests
