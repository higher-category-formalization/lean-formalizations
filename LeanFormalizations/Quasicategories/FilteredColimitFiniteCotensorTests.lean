module

import LeanFormalizations.Quasicategories.FilteredColimitFiniteCotensor
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import Mathlib.CategoryTheory.Functor.OfSequence

open CategoryTheory Limits MonoidalClosed
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint)
open scoped Simplicial

noncomputable section

universe u v w

-- A caller can supply abstract universe bounds or use a common maximum.
example {J : Type w} [Category.{v} J] [IsFiltered J] [UnivLE.{v, u}] [UnivLE.{w, u}]
    (F : J ⥤ SSet.{u}) (K : SSet.{u}) [K.Finite] : IsIso (colimit.post F (ihom K)) :=
  inferInstance

example {J : Type w} [Category.{v} J] [IsFiltered J]
    (F : J ⥤ SSet.{max u v w}) (K : SSet.{max u v w}) [K.Finite] :
    IsIso (colimit.post F (ihom K)) :=
  inferInstance

-- The degree of the standard simplex increases at each stage.
private abbrev simplexSequence : ℕ ⥤ SSet.{1} :=
  Functor.ofSequence (X := fun n ↦ (Δ[n] : SSet.{1}))
    (fun n ↦ SSet.stdSimplex.map (SimplexCategory.δ (Fin.last n).succ))

-- The index category is strictly smaller than the universe of simplicial sets.
example : IsIso (colimit.post simplexSequence (ihom (Δ[1] : SSet.{1}))) :=
  inferInstance

-- On the stage-one arrow space, the comparison followed by either endpoint
-- is the stage endpoint followed by the original colimit injection.
example (i : Fin 2) :
    colimit.ι (simplexSequence ⋙ ihom (Δ[1] : SSet.{1})) 1 ≫
        colimit.post simplexSequence (ihom (Δ[1] : SSet.{1})) ≫
        arrowEndpoint (colimit simplexSequence) i =
      arrowEndpoint (simplexSequence.obj 1) i ≫ colimit.ι simplexSequence 1 := by
  rw [← Category.assoc, colimit.ι_post]
  let pathObject := (ihom (Δ[1] : SSet.{1})).obj (simplexSequence.obj 1)
  let ev := uncurry (𝟙 pathObject)
  have h : curry ev = 𝟙 pathObject := curry_uncurry _
  calc
    _ = (curry ev ≫ (ihom (Δ[1] : SSet.{1})).map (colimit.ι simplexSequence 1)) ≫
          arrowEndpoint (colimit simplexSequence) i := by rw [h, Category.id_comp]
    _ = (leftCylinderEndpoint i pathObject ≫ ev) ≫ colimit.ι simplexSequence 1 := by
      rw [← curry_natural_right, curry_arrowEndpoint, Category.assoc]
    _ = _ := by rw [← curry_arrowEndpoint, h, Category.id_comp]

#print axioms SSet.preservesFilteredColimitsOfSize_ihom
