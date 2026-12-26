module

import LeanFormalizations.Quasicategories.FatJoinComparison

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Prod Simplicial

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev z : (Δ[0] : SSet.{0}) ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev o : (Δ[0] : SSet.{0}) ⟶ I := stdSimplex.δ (0 : Fin 2)

/-- The cylinder crosses the actual edge with left label 1 and right label 0. -/
private def cylinderEdge : I ⟶ (I ⊗ I) ⊗ I :=
  lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 I)

private abbrev mixedEdge := cylinderEdge ≫ fatJoinCylinder I I

private theorem zero_cylinderEdge :
    z ≫ cylinderEdge = lift o z ≫ (SSet.ι₀ : I ⊗ I ⟶ _) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [cylinderEdge, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · simp [cylinderEdge, stdSimplex.δ_one_eq_const, SSet.comp_const]
  · simp [cylinderEdge, stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem one_cylinderEdge :
    o ≫ cylinderEdge = lift o z ≫ (SSet.ι₁ : I ⊗ I ⟶ _) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [cylinderEdge, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · simp [cylinderEdge, stdSimplex.δ_one_eq_const, SSet.comp_const]
  · simp [cylinderEdge, stdSimplex.δ_zero_eq_const, SSet.comp_const]

example :
    mixedEdge ≫ fatJoinComparison I I ≫ simplicialJoinColor I I = 𝟙 I ∧
    z ≫ mixedEdge ≫ fatJoinComparison I I = o ≫ simplicialJoinInl I I ∧
    o ≫ mixedEdge ≫ fatJoinComparison I I = z ≫ simplicialJoinInr I I := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mixedEdge, fatJoinComparison_color, cylinderEdge]
  · rw [show mixedEdge = _ from rfl, ← Category.assoc, ← Category.assoc, zero_cylinderEdge]
    simp [ι₀_fatJoinCylinderComparison]
  · rw [show mixedEdge = _ from rfl, ← Category.assoc, ← Category.assoc, one_cylinderEdge]
    simp [ι₁_fatJoinCylinderComparison]

-- The actual zero fiber has no vertex when the left factor is empty.
example (v : (Δ[0] : SSet.{0}) ⟶ fatJoin (⊥_ SSet.{0}) I) :
    v ≫ fatJoinProjection (⊥_ SSet.{0}) I ≠ z := by
  intro h
  let a := (isPullback_fatJoinInl_projection (⊥_ SSet.{0}) I).lift v (𝟙 _)
    (h.trans (Category.id_comp z).symm)
  have initial :
      IsInitial ((⊥_ SSet.{0}).obj (op ⦋0⦌)) :=
    IsInitial.isInitialObj ((evaluation _ (Type 0)).obj (op ⦋0⦌)) _ initialIsInitial
  exact ((Types.initial_iff_empty _).1 ⟨initial⟩).false
    (a.app _ (stdSimplex.obj₀Equiv.symm 0))

-- Specialize the natural map along a genuinely constant map in the first factor.
example :
    fatJoin.map (SSet.const (stdSimplex.obj₀Equiv.symm 0) : I ⟶ I) (𝟙 I) ≫
        fatJoinComparison I I =
      fatJoinComparison I I ≫ simplicialJoinBifunctor.map
        ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : I ⟶ I) ×ₘ 𝟙 I) :=
  fatJoinComparison_naturality _ _

end
end LeanFormalizations.Quasicategories
