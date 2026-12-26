module

import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalenceTests

private abbrev base : SSet.{0} := Λ[2, 1]
private noncomputable abbrev projection : (base ⊗ coherentIso.{0}) ⟶ base := fst _ _

private noncomputable abbrev compare : Over.mk (𝟙 base) ⟶ Over.mk projection :=
  Over.homMk (lift (𝟙 base) (SSet.const coherentIso.x₀)) (CartesianMonoidalCategory.lift_fst _ _)

private noncomputable abbrev forget : Over.mk projection ⟶ Over.mk (𝟙 base) :=
  Over.homMk projection (Category.comp_id _)

-- Over the inner horn, the chosen-endpoint inclusion is a categorical equivalence
-- and omits every vertex over the other endpoint of the walking isomorphism.
example : categoricalEquivalences compare.left ∧
    ¬ Function.Surjective (compare.left.app (op ⦋0⦌)) := by
  have hp := coherentIso.rlp_cylinder_fst base
  have hLeft : leftFibrations projection := by
    rintro _ _ _ @⟨n, i, hi⟩
    exact hp (horn (n + 1) i).ι (monomorphisms.infer_property _)
  have hSec : compare ≫ forget = 𝟙 _ :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.lift_fst _ _)
  refine ⟨categoricalEquivalences_of_leftFibrations_of_vertexFibers compare
    (leftFibrations.id_mem _) hLeft ?_, ?_⟩
  · intro v
    let F := Over.pullback v ⋙ Over.forget (Δ[0] : SSet.{0}) ⋙ toKanHomotopyCategory
    have : IsIso (F.map forget) := kanIso_pullback_of_rlp_monomorphisms forget hp v
    have : IsIso (F.map compare ≫ F.map forget) := by
      rw [← F.map_comp, hSec, F.map_id]
      infer_instance
    exact IsIso.of_isIso_comp_right (F.map compare) (F.map forget)
  · let b : (Δ[0] : SSet.{0}) ⟶ base :=
      stdSimplex.δ (1 : Fin 2) ≫ horn.ι (1 : Fin 3) 0 (by decide)
    let outside := lift b (SSet.const coherentIso.x₁)
    intro hSurj
    obtain ⟨v, hv⟩ := hSurj (SSet.yonedaEquiv outside)
    have hPoint : (SSet.const v : (Δ[0] : SSet.{0}) ⟶ base) ≫ compare.left = outside := by
      apply SSet.yonedaEquiv.injective
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hEndpoints := congrArg (· ≫ snd base coherentIso.{0}) hPoint
    have hSnd : compare.left ≫ snd base coherentIso.{0} = SSet.const coherentIso.x₀ :=
      CartesianMonoidalCategory.lift_snd _ _
    rw [Category.assoc, hSnd, SSet.comp_const] at hEndpoints
    change SSet.const coherentIso.x₀ = lift b (SSet.const coherentIso.x₁) ≫ snd base coherentIso.{0}
      at hEndpoints
    rw [CartesianMonoidalCategory.lift_snd] at hEndpoints
    have hz := congrArg (fun f ↦ SSet.yonedaEquiv f) hEndpoints
    simp only [SSet.yonedaEquiv_const] at hz
    exact Bool.false_ne_true (congrArg (fun z : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (z.obj 0)) hz)

end LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalenceTests
