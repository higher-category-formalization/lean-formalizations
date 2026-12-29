module

import RiehlVerity.Quasicategories.SimplicialSplitFibration
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Boundary lifting recovers a relative homotopy with either chosen endpoint
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (lift fst)
open scoped Simplicial

universe u

namespace SSet.SimplicialSplitFibrationTests

local instance : Quasicategory coherentIso.{u} :=
  inferInstanceAs (Quasicategory (nerve WalkingIso))

-- Pick either vertex as section of the collapse.
example (x : coherentIso.{u} _⦋0⦌) :
    let p := terminal.from coherentIso.{u}
    ∃ H : coherentIso ⊗ coherentIso ⟶ coherentIso.{u},
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = 𝟙 _ ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = p ≫ SSet.const x ∧
      H ≫ p = fst _ _ ≫ p :=
  exists_splitCylinder_of_section coherentIso.rlp_terminal_from (SSet.const x)
    (terminal.hom_ext _ _)

-- An equivalence by itself need not lift all boundaries. No section can reach the other vertex.
example :
    HasCoherentHomotopyInverse coherentIso.sourceInclusion.{u} ∧
      ¬ (∀ n, HasLiftingProperty (boundary.{u} n).ι coherentIso.sourceInclusion) := by
  let : Quasicategory (Δ[0] : SSet.{u}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).mpr
      ⟨innerFibrations.of_isIso _⟩
  refine ⟨(categoricalEquivalences_iff_hasCoherentHomotopyInverse _).mp
    coherentIso.categoricalEquivalence_sourceInclusion, ?_⟩
  intro h
  have eq := trivialFibration_iff_splitCylinder coherentIso.sourceInclusion.{u}
  obtain ⟨_, s, _, hs, _⟩ := eq.2.mp (eq.1.mp h)
  rw [coherentIso.sourceInclusion_eq_const, SSet.comp_const] at hs
  have e := congrArg (fun f : coherentIso.{u} ⟶ coherentIso.{u} ↦
    f.app (op ⦋0⦌) coherentIso.x₁) hs
  change coherentIso.x₀ = coherentIso.x₁ at e
  exact Bool.false_ne_true (congrArg (fun z : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (z.obj 0)) e)

example {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B)
    (hi : quasicategoryIsofibrations f) (s : B ⟶ A) (hs : s ≫ f = 𝟙 B)
    (H : A ⊗ coherentIso ⟶ A)
    (h₀ : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = 𝟙 A)
    (h₁ : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = f ≫ s)
    (hB : H ≫ f = fst A coherentIso ≫ f) (n : ℕ) :
    HasLiftingProperty (boundary.{u} n).ι f :=
  let eq := trivialFibration_iff_splitCylinder f
  eq.1.mpr (eq.2.mpr ⟨hi, s, H, hs, h₀, h₁, hB⟩) n

end SSet.SimplicialSplitFibrationTests
