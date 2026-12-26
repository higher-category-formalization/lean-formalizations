import LeanFormalizations

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

-- No quasicategory assumption is available on this indexing horn.
example (x : (Λ[2, (1 : Fin 3)] : SSet.{0}) _⦋0⦌) :
    rightAnodyneExtensions (SSet.const (X := (Δ[0] : SSet.{0})) (pointOvercategoryIdentity x)) :=
  rightAnodyneExtensions_pointOvercategoryIdentity x

private def middleVertex : (Λ[2, (1 : Fin 3)] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (1 : Fin 3), by
    rw [horn_obj_zero]
    exact Set.mem_univ _⟩

-- The actual identity inclusion lies over the prescribed vertex of the horn.
example :
    let i : (Δ[0] : SSet.{0}) ⟶ _ := SSet.const (pointOvercategoryIdentity middleVertex)
    rightAnodyneExtensions i ∧
      i ≫ leftJoinExtensionsProjection (SSet.const middleVertex) = SSet.const middleVertex :=
  ⟨rightAnodyneExtensions_pointOvercategoryIdentity middleVertex,
    pointOvercategoryIdentity_comp_projection middleVertex⟩

end LeanFormalizations.Quasicategories
