module

import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.Isofibrations
import LeanFormalizations.Quasicategories.KanReplacement
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option autoImplicit false

universe u

-- The inclusion of one end of the walking isomorphism satisfies the criterion in
-- every universe. It fails the lift of the walking isomorphism against itself.
example : ¬ quasicategoryIsofibrations coherentIso.sourceInclusion.{u} ∧
    (mapHomotopyCategory coherentIso.sourceInclusion.{u}).EssSurj ∧
    ∀ x y, HasSimplicialHomotopyInverse
      (rightMappingSpaceMap coherentIso.sourceInclusion.{u} x y) := by
  let : coherentIso.{u}.Quasicategory :=
    inferInstanceAs (Quasicategory (nerve WalkingIso))
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  refine ⟨?_, (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    coherentIso.sourceInclusion.{u}).1
    coherentIso.categoricalEquivalence_sourceInclusion⟩
  intro h
  have := ((quasicategoryIsofibrations_iff _).1 h).2
  have sq : CommSq (𝟙 _) coherentIso.sourceInclusion.{u} coherentIso.sourceInclusion.{u}
      (𝟙 _) := ⟨by simp⟩
  have hc : (SSet.const coherentIso.x₀ : coherentIso.{u} ⟶ coherentIso.{u}) =
      𝟙 coherentIso.{u} := by
    simpa only [coherentIso.sourceInclusion_eq_const, SSet.comp_const] using sq.fac_right
  have hconst := congrArg (fun f : coherentIso.{u} ⟶ coherentIso.{u} ↦
    (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ≫ f) hc
  rw [SSet.comp_const, Category.comp_id] at hconst
  have h₀₁ : coherentIso.x₀.{u} = coherentIso.x₁ := by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hconst
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) h₀₁)

-- The empty nerve has no ordered pairs to test. Its map to the point fails essential
-- surjectivity.
example :
    let E := nerve (Discrete (PEmpty.{u + 1}))
    let f : E ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
    (∀ x y, HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y)) ∧
      ¬ categoricalEquivalences f := by
  intro E f
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  classical
  refine ⟨fun x _ ↦ PEmpty.elim (nerveEquiv x).as, fun hf ↦ ?_⟩
  let : (mapHomotopyCategory f).EssSurj :=
    (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).1 hf |>.1
  obtain ⟨a, -⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f)
    (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
  exact PEmpty.elim (nerveEquiv x).as
