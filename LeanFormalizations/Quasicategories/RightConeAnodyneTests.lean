module

import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

-- The empty-to-point case selects the terminal vertex of the cone edge.
example :
    let P := (Δ[0] : SSet.{u})
    let E : P.Subcomplex := ⊥
    let f := simplicialJoinBifunctor.map (E.ι ×ₘ 𝟙 P)
    rightAnodyneExtensions f ∧ simplicialJoinInr E P ≫ f = simplicialJoinInr P P := by
  dsimp only
  exact ⟨rightAnodyneExtensions_simplicialJoin_map_point (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι,
    (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)⟩

-- A nonempty positive-dimensional boundary gives a Kan-anodyne cone map.
example :
    SSet.anodyneExtensions (simplicialJoinBifunctor.map
      ((SSet.boundary.{u} 2).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
  anodyneExtensions_simplicialJoin_map_point (SSet.boundary.{u} 2).ι

-- Use the initial vertex of the walking edge to attach its actual right cone.
example : leftAnodyneExtensions (simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0]) :=
  leftAnodyneExtensions_simplicialJoinInl_point_of_anodyne_vertex (SSet.stdSimplex.δ (1 : Fin 2))
    (leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_initialEndpoint)

example : SSet.anodyneExtensions (simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0]) :=
  anodyneExtensions_simplicialJoinInl_point_of_anodyne_vertex (SSet.stdSimplex.δ (1 : Fin 2))
    (leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_initialEndpoint)

end LeanFormalizations.Quasicategories
