module

import LeanFormalizations.Quasicategories.WalkingArrowCellComplex
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.WalkingArrowCellComplexTests

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section

-- Two enriched edges meet at W(Δ[0]). Give their forward homs the *different*
-- edges 01 and 12 of Δ[2]. The unmarked pushout glues both prescriptions.
private abbrev e₀₁ := walkingSimplicialArrow.map (stdSimplex.{0}.δ (2 : Fin 3))
private abbrev e₁₂ := walkingSimplicialArrow.map (stdSimplex.{0}.δ (0 : Fin 3))

example : ∃ d : asSCat (Λ[2, 1] : SSet.{0}) ⟶ asSCat (Δ[2] : SSet.{0}),
    walkingSimplicialArrow.map horn₂₁.ι₀₁ ≫ d = e₀₁ ∧
    walkingSimplicialArrow.map horn₂₁.ι₁₂ ≫ d = e₁₂ ∧
    e₀₁.map .source .target ≠ e₁₂.map .source .target := by
  have p := walkingSimplicialArrow.map_isPushout horn₂₁.isPushout.{0}
  have w : walkingSimplicialArrow.map (stdSimplex.δ (0 : Fin 2)) ≫ e₀₁ =
      walkingSimplicialArrow.map (stdSimplex.δ (1 : Fin 2)) ≫ e₁₂ := by
    rw [e₀₁, e₁₂, ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg walkingSimplicialArrow.map
    have h := congrArg (· ≫ Λ[2, 1].ι) horn₂₁.isPushout.{0}.w
    simpa only [Category.assoc, horn₂₁.ι₀₁, horn₂₁.ι₁₂, horn.ι_ι] using h
  refine ⟨p.desc e₀₁ e₁₂ w, p.inl_desc .., p.inr_desc .., ?_⟩
  intro h
  have e := congrArg (fun q : (Δ[1] : SSet.{0}) ⟶ Δ[2] ↦
    stdSimplex.obj₀Equiv (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) h
  exact (by decide : (0 : Fin 3) ≠ 1) e

end
end LeanFormalizations.Quasicategories.WalkingArrowCellComplexTests
