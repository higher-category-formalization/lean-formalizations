module

import LeanFormalizations.Quasicategories.LeftFibrationExtensionClosure
import LeanFormalizations.Quasicategories.Isofibrations

/-! A vertex inclusion is an arrow retract of an edge inclusion. The codomain
section uses the edge (0, 2), while the edge being retracted is (0, 1). -/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev A : SSet.{0} := Δ[0]
private abbrev B : SSet.{0} := Δ[1]
private abbrev C : SSet.{0} := Δ[2]

private abbrev vertex : A ⟶ B := stdSimplex.map (SimplexCategory.δ 1)
private abbrev edge₀₁ : B ⟶ C := stdSimplex.map (SimplexCategory.δ 2)
private abbrev edge₀₂ : B ⟶ C := stdSimplex.map (SimplexCategory.δ 1)
private abbrev collapseEdge : B ⟶ A := stdSimplex.map (SimplexCategory.σ 0)
private abbrev collapseFirst : C ⟶ B := stdSimplex.map (SimplexCategory.σ 0)
private abbrev collapseLast : C ⟶ B := stdSimplex.map (SimplexCategory.σ 1)

private def vertexRetract : RetractArrow vertex edge₀₁ where
  i := Arrow.homMk vertex edge₀₂ (by
    change vertex ≫ edge₀₁ = vertex ≫ edge₀₂
    simp only [vertex, edge₀₁, edge₀₂, ← Functor.map_comp]
    apply congrArg
    ext k
    fin_cases k
    rfl)
  r := Arrow.homMk collapseEdge collapseFirst (by
    change collapseEdge ≫ vertex = edge₀₁ ≫ collapseFirst
    simp only [vertex, edge₀₁, collapseEdge, collapseFirst, ← Functor.map_comp]
    apply congrArg
    ext k
    fin_cases k <;> rfl)
  retract := by
    apply Arrow.hom_ext
    · change vertex ≫ collapseEdge = 𝟙 A
      simp [vertex, collapseEdge, ← Functor.map_comp, SimplexCategory.δ_comp_σ_succ']
    · change edge₀₂ ≫ collapseFirst = 𝟙 B
      simp [edge₀₂, collapseFirst, ← Functor.map_comp, SimplexCategory.δ_comp_σ_succ']

private theorem edgeExtensions : admitsLeftFibrationExtensions edge₀₁ :=
  admitsLeftFibrationExtensions_of_retraction collapseLast (by
    simp [edge₀₁, collapseLast, ← Functor.map_comp, SimplexCategory.δ_comp_σ_succ'])

private theorem vertexExtensions : admitsLeftFibrationExtensions vertex :=
  admitsLeftFibrationExtensions.of_retract vertexRetract edgeExtensions

example : admitsLeftFibrationExtensions (vertex ≫ edge₀₁) :=
  admitsLeftFibrationExtensions.comp_mem _ _ vertexExtensions edgeExtensions

-- The actual fiber contains an edge with different endpoints.
example : ∃ x y : coherentIso.{0} _⦋0⦌, x ≠ y ∧ Nonempty (Edge x y) := by
  refine ⟨_, _, ?_, ⟨coherentIso.hom⟩⟩
  intro h
  exact (by decide : false ≠ true) (congrArg (fun z ↦ (z.obj 0).as.down) h)

example : ∃ (F : SSet.{0}) (q : F ⟶ B) (e : A ⨯ coherentIso.{0} ⟶ F),
    leftFibrations q ∧
      ∃ iso : A ⨯ coherentIso.{0} ≅ pullback q vertex,
        iso.hom ≫ pullback.fst q vertex = e ∧
        iso.hom ≫ pullback.snd q vertex = prod.fst := by
  have h : leftFibrations (terminal.from coherentIso.{0}) := by
    rintro _ _ _ @⟨n, k, hk⟩
    exact coherentIso.rlp_terminal_from _ inferInstance
  obtain ⟨F, q, e, hq, he⟩ := vertexExtensions prod.fst
    (leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' A coherentIso.{0}).flip h)
  exact ⟨F, q, e, hq, he.isoPullback, he.isoPullback_hom_fst, he.isoPullback_hom_snd⟩

end LeanFormalizations.Quasicategories
