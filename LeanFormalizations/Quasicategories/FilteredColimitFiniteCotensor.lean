module

public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Finite simplicial cotensors preserve filtered colimits

The degree-`n` simplices of the actual cotensor by `K` are represented by
`K ⊗ Δ[n]`. When `K` is finite this representing object is finitely presentable.

For `K = Δ[1]`, this compares the colimit of the path spaces with the path space
of the colimit base in the homotopy-pullback calculation of
[HTT 5.3.3.3, April 9, 2017, printed pp. 394–395](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

universe u v w

namespace SSet

noncomputable section

private def evaluationIhomIso (K : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    coyoneda.obj (op (K ⊗ stdSimplex.obj n.unop)) ≅
      ihom K ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj n := by
  let evaluationIso :
      coyoneda.obj (op (stdSimplex.{u}.obj n.unop)) ≅
        (evaluation SimplexCategoryᵒᵖ (Type u)).obj n :=
    NatIso.ofComponents (fun _ ↦ SSet.yonedaEquiv.toIso) (by
      intro X Y f
      ext g
      exact SSet.yonedaEquiv_comp g f)
  exact ((ihom.adjunction K).compCoyonedaIso.app (op (stdSimplex.obj n.unop))) ≪≫
    Functor.isoWhiskerLeft (ihom K) evaluationIso

/-- The actual internal hom out of a finite simplicial set preserves filtered colimits. -/
instance preservesFilteredColimitsOfSize_ihom (K : SSet.{u}) [K.Finite]
    [UnivLE.{v, u}] [UnivLE.{w, u}] :
    PreservesFilteredColimitsOfSize.{v, w} (ihom K) where
  preserves_filtered_colimits J _ _ :=
    preservesColimitsOfShape_of_evaluation (ihom K) J fun n ↦ by
      let : PreservesFilteredColimitsOfSize.{v, w}
          (coyoneda.obj (op (K ⊗ stdSimplex.obj n.unop))) :=
        preservesFilteredColimitsOfSize_of_univLE.{u, u, v, w} _
      exact preservesColimitsOfShape_of_natIso (evaluationIhomIso K n)

end

end SSet
