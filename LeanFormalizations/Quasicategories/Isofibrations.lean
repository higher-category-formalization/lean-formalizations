module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Isofibrations of quasicategories

The lifting criterion for isofibrations between quasicategories tests the inner
horns and the source inclusion of the walking coherent isomorphism. For the
comparison with the edge-lifting formulation, see
`Isofibration.of_hasLiftingProperty_vertex` in
`Shamrock-Frost/atoms-formal` at `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite
open scoped Simplicial

universe u

namespace SSet

/-- The inclusion of the source of the walking coherent isomorphism. -/
def coherentIso.sourceInclusion : Δ[0] ⟶ coherentIso.{u} :=
  yonedaEquiv.symm coherentIso.x₀

/-- Maps lifting against both the inner horns and the source inclusion of the
walking coherent isomorphism. This is the isofibration lifting criterion between
quasicategories. -/
def quasicategoryIsofibrations : MorphismProperty SSet.{u} :=
  innerFibrations ⊓ (ofHoms (fun _ : Unit ↦ coherentIso.sourceInclusion.{u})).rlp
deriving IsMultiplicative, RespectsIso, IsStableUnderBaseChange, IsStableUnderRetracts

theorem quasicategoryIsofibrations_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    quasicategoryIsofibrations p ↔
      InnerFibration p ∧ HasLiftingProperty coherentIso.sourceInclusion p := by
  rw [quasicategoryIsofibrations, inf_iff, innerFibration_iff,
    rlp_ofHoms_iff_hasLiftingProperty]

/-- Every quasicategory satisfies the isofibration lifting criterion over a point. -/
theorem quasicategoryIsofibrations_terminal_from (Q : SSet.{u}) [Quasicategory Q] :
    quasicategoryIsofibrations (terminal.from Q) := by
  refine (quasicategoryIsofibrations_iff _).2 ⟨inferInstance, ⟨?_⟩⟩
  intro f g sq
  refine CommSq.HasLift.mk' ⟨SSet.const (yonedaEquiv f), ?_, terminal.hom_ext _ _⟩
  rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

-- The walking arrow is a quasicategory with a noninvertible arrow.
example : quasicategoryIsofibrations (terminal.from (nerve (Fin 2))) :=
  quasicategoryIsofibrations_terminal_from _

-- A lift of the identity square would have to reach the other endpoint.
example : ¬ quasicategoryIsofibrations coherentIso.sourceInclusion.{u} := by
  intro h
  have := ((quasicategoryIsofibrations_iff _).1 h).2
  have sq : CommSq (𝟙 _) coherentIso.sourceInclusion.{u} coherentIso.sourceInclusion.{u}
      (𝟙 _) := ⟨by simp⟩
  have h₀₁ := congrArg (fun f : coherentIso.{u} ⟶ coherentIso.{u} ↦
    f.app (op ⦋0⦌) coherentIso.x₁) sq.fac_right
  change coherentIso.x₀ = coherentIso.x₁ at h₀₁
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) h₀₁)

end SSet
