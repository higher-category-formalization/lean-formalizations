import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits

/-!
Regression for Cisinski, Higher Categories and Homotopical Algebra, Proposition 3.4.13.
Both actual join functors to the category under the fixed factor preserve arbitrary
small colimits. The tests retain the original fixed-factor inclusions and maps,
and use both empty and disconnected diagrams.
-/

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace LeanFormalizations.Regression

open LeanFormalizations.Quasicategories

-- The original arbitrary small shape, in both orientations.
example (K : SSet.{u}) (J : Type v) [Category.{w} J] [Small.{u} J] :
    PreservesColimitsOfShape J (simplicialJoinUnderLeft K) :=
  simplicialJoinUnderLeft_preservesColimitsOfShape K J

example (K : SSet.{u}) (J : Type v) [Category.{w} J] [Small.{u} J] :
    PreservesColimitsOfShape J (simplicialJoinUnderRight K) :=
  simplicialJoinUnderRight_preservesColimitsOfShape K J

-- Retain the actual inclusion of the fixed factor and the varying map.
example (K X Y : SSet.{u}) (f : X ⟶ Y) :
    simplicialJoinInl K X ≫ ((simplicialJoinUnderLeft K).map f).right =
      simplicialJoinInl K Y := by
  change ((simplicialJoinUnderLeft K).obj X).hom ≫
    ((simplicialJoinUnderLeft K).map f).right = ((simplicialJoinUnderLeft K).obj Y).hom
  exact Under.w _

example (K X Y : SSet.{u}) (f : X ⟶ Y) :
    simplicialJoinInr X K ≫ ((simplicialJoinUnderRight K).map f).right =
      simplicialJoinInr Y K := by
  change ((simplicialJoinUnderRight K).obj X).hom ≫
    ((simplicialJoinUnderRight K).map f).right = ((simplicialJoinUnderRight K).obj Y).hom
  exact Under.w _

-- The underlying maps are the indicated join maps for different moving vertices.
example : ((simplicialJoinUnderLeft (Δ[1] : SSet.{u})).map
    (SSet.stdSimplex.δ (0 : Fin 2))).right =
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) := rfl

example : ((simplicialJoinUnderRight (Δ[1] : SSet.{u})).map
    (SSet.stdSimplex.δ (1 : Fin 2))).right =
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u})) := rfl

-- Empty diagrams are permitted; this would not be true for joins followed by forget.
example (K : SSet.{u}) :
    PreservesColimitsOfShape (Discrete PEmpty.{1}) (simplicialJoinUnderLeft K) :=
  simplicialJoinUnderLeft_preservesColimitsOfShape K _

example (K : SSet.{u}) :
    PreservesColimitsOfShape (Discrete PEmpty.{1}) (simplicialJoinUnderRight K) :=
  simplicialJoinUnderRight_preservesColimitsOfShape K _

-- Actual disconnected two-object diagrams, with a non-point fixed factor,
-- in each orientation. This tests a colimiting cocone, not only an instance.
noncomputable example : IsColimit ((simplicialJoinUnderLeft (Δ[1] : SSet.{u})).mapCocone
    (colimit.cocone
      (Discrete.functor fun i : Fin 2 ↦ if i = 0 then (Δ[0] : SSet.{u}) else Δ[2]))) := by
  let := simplicialJoinUnderLeft_preservesColimitsOfShape (Δ[1] : SSet.{u}) (Discrete (Fin 2))
  exact isColimitOfPreserves _ (colimit.isColimit _)

noncomputable example : IsColimit ((simplicialJoinUnderRight (Δ[1] : SSet.{u})).mapCocone
    (colimit.cocone
      (Discrete.functor fun i : Fin 2 ↦ if i = 0 then (Δ[0] : SSet.{u}) else Δ[2]))) := by
  let := simplicialJoinUnderRight_preservesColimitsOfShape (Δ[1] : SSet.{u}) (Discrete (Fin 2))
  exact isColimitOfPreserves _ (colimit.isColimit _)

end LeanFormalizations.Regression
