module

import LeanFormalizations.Quasicategories.PrescribedCoherentInverse
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace PrescribedCoherentInverseTests

private abbrev point := (Δ[0] : SSet.{0})
private abbrev interval := coherentIso.{0}
private abbrev includeSource : point ⟶ interval := coherentIso.sourceInclusion
private noncomputable abbrev collapse : interval ⟶ point := stdSimplex.isTerminalObj₀.from _

-- The prescribed left inverse maps to the point. The recovered cylinder
-- lives on the two-vertex interval and starts at the constant source map.
example :
    categoricalEquivalences collapse ∧
      ∃ H : interval ⊗ interval ⟶ interval,
        (lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = collapse ≫ includeSource) ∧
        (lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = 𝟙 interval) ∧
        (lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H ≠
          lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H) := by
  let : point.KanComplex := kanComplex_standardPoint
  let : interval.Quasicategory := inferInstanceAs (Quasicategory (nerve WalkingIso))
  have h₀ : lift (𝟙 point) (SSet.const coherentIso.x₀) ≫ fst point interval =
      includeSource ≫ collapse := stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : lift (𝟙 point) (SSet.const coherentIso.x₁) ≫ fst point interval =
      𝟙 point := CartesianMonoidalCategory.lift_fst _ _
  obtain ⟨hCollapse, H, hStart, hFinish⟩ :=
    categoricalEquivalences_and_coherentRightInverse_of_coherentLeftInverse
      coherentIso.categoricalEquivalence_sourceInclusion collapse (fst point interval) h₀ h₁
  refine ⟨hCollapse, H, hStart, hFinish, fun h ↦ ?_⟩
  rw [hStart, hFinish] at h
  let x : point ⟶ interval := SSet.const coherentIso.x₁
  have hAt := congrArg (x ≫ ·) h
  change x ≫ collapse ≫ coherentIso.sourceInclusion = x ≫ 𝟙 interval at hAt
  rw [coherentIso.sourceInclusion_eq_const, SSet.comp_const, Category.comp_id] at hAt
  have hVertices := congrArg (fun f : point ⟶ interval ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv f).obj 0)) hAt
  change WalkingIso.equivBool ((SSet.yonedaEquiv (SSet.const coherentIso.x₀ : point ⟶ interval)).obj 0) =
    WalkingIso.equivBool ((SSet.yonedaEquiv (SSet.const coherentIso.x₁ : point ⟶ interval)).obj 0) at hVertices
  simp only [SSet.yonedaEquiv_const] at hVertices
  exact Bool.false_ne_true hVertices

end PrescribedCoherentInverseTests
