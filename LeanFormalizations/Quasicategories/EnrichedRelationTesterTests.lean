module

import LeanFormalizations.Quasicategories.EnrichedRelationTester
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.EnrichedRelationTesterTests

open EnrichedRelationTester RightMappingComparison
attribute [local instance] enrichedFunctorCategory
noncomputable section

private abbrev K := (Λ[2, 1] : SSet.{0})
private abbrev B := (Δ[2] : SSet.{0})
private abbrev j : K ⟶ B := (horn 2 1).ι
private abbrev x (b : Fin 3) : B _⦋0⦌ := stdSimplex.obj₀Equiv.symm b

-- This nonconstant simplex of the very same locus does extend its own horn. It runs
-- along the first edge of the inner horn after repeating vertex 0.
private abbrev run : B ⟶ K := stdSimplex.σ (0 : Fin 2) ≫ horn₂₁.ι₀₁
private theorem moves : run.app _ (x 0) ≠ run.app _ (x 2) := by
  intro h
  have e := congrArg (fun a : K _⦋0⦌ ↦ stdSimplex.obj₀Equiv a.val) h
  exact (by decide : (0 : Fin 3) ≠ 1) e

example : ∃ G : Labelled B (leftMap K) (rightMap K),
    parameter j ≫ G.val = (classify K K (j ≫ run)).val ∧
    leading _ _ G = run ≫ inclusion K ∧ long _ _ G = (run ≫ inclusion K) ≫ leftMap K ∧
    (leading _ _ G).app _ (x 0) ≠ (leading _ _ G).app _ (x 2) := by
  refine ⟨classify K B run, classify_pre K j run, classify_leading K run, classify_long K run, ?_⟩
  rw [classify_leading]
  let := inclusion_mono K
  exact fun e ↦ moves (injective_of_mono ((inclusion K).app (op ⦋0⦌)) e)

-- Giving up the second label really loses the equation: any unrestricted Kan filler
-- does give a functor after collapsing the labels, but it cannot extend the specified functor.
example : ∃ (t : B ⟶ ambient K) (G : tester B ⟶ target K),
    j ≫ t = inclusion K ∧ t ≫ leftMap K ≠ t ≫ rightMap K ∧
    G.obj = id ∧ HEq (G.map .left .mid) t ∧ HEq (G.map .left .right) (t ≫ leftMap K) ∧
    ¬ Keeps G ∧
    parameter j ≫ G ≠ (classify K K (𝟙 K)).val := by
  obtain ⟨_, ⟨t, ht⟩, fail, miss⟩ := horn_obstruction.{0} 0 1
  refine ⟨t, collapse (leftMap K) (rightMap K) t, ht, fail t ht, rfl, HEq.rfl, HEq.rfl,
    ?_, fun e ↦ miss ⟨_, e⟩⟩
  rintro ⟨_, he⟩
  have e : (SSet.const (Y := labels.{0}) (ULift.up false) : labels ⟶ labels) = 𝟙 _ :=
    (Category.comp_id _).symm.trans he
  exact Bool.false_ne_true (congrArg (fun m : labels.{0} ⟶ labels ↦ (m.app (op ⦋0⦌) ⟨true⟩).down) e)

end
end LeanFormalizations.Quasicategories.EnrichedRelationTesterTests
