module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Left and right fibrations

Joyal's left and right lifting classes in Lurie's *Higher Topos Theory*,
Definition 2.0.0.3. Both apply to arbitrary simplicial sets.
-/

@[expose] public section

open CategoryTheory MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The horn inclusions `Λ[n, i] ⟶ Δ[n]` with `0 ≤ i < n`. -/
inductive leftHornInclusions : MorphismProperty SSet.{u} where
  | intro {n : ℕ} (i : Fin (n + 2)) (hi : i < Fin.last (n + 1)) :
      leftHornInclusions Λ[n + 1, i].ι

/-- The horn inclusions `Λ[n, i] ⟶ Δ[n]` with `0 < i ≤ n`. -/
inductive rightHornInclusions : MorphismProperty SSet.{u} where
  | intro {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i) :
      rightHornInclusions Λ[n + 1, i].ι

/-- Left fibrations have the right lifting property with respect to the left horns. -/
def leftFibrations : MorphismProperty SSet.{u} := leftHornInclusions.rlp
deriving IsMultiplicative, IsStableUnderBaseChange

/-- Right fibrations have the right lifting property with respect to the right horns. -/
def rightFibrations : MorphismProperty SSet.{u} := rightHornInclusions.rlp
deriving IsMultiplicative, IsStableUnderBaseChange

/-- Left anodyne maps have the left lifting property against all left fibrations. -/
def leftAnodyneExtensions : MorphismProperty SSet.{u} := leftFibrations.llp

/-- Right anodyne maps have the left lifting property against all right fibrations. -/
def rightAnodyneExtensions : MorphismProperty SSet.{u} := rightFibrations.llp

/-- Every left fibration is an inner fibration. -/
theorem leftFibrations_le_innerFibrations :
    leftFibrations.{u} ≤ SSet.innerFibrations :=
  antitone_rlp (fun _ _ _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)

/-- Every right fibration is an inner fibration. -/
theorem rightFibrations_le_innerFibrations :
    rightFibrations.{u} ≤ SSet.innerFibrations :=
  antitone_rlp (fun _ _ _ ⟨i, hi, _⟩ ↦ ⟨i, hi⟩)

private def terminalVertexInclusion : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)

-- The terminal endpoint of the walking arrow has left lifts.
example : leftFibrations terminalVertexInclusion.{u} := by
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
      apply (SSet.mem_horn_iff_notMem_range _ i).2
      refine ⟨Fin.last (n + 1), hi.ne', ?_⟩
      rintro ⟨a, ha⟩
      have h := congr_arg Fin.val ha
      change (0 : ℕ) = n + 1 at h
      omega⟩
  have hg : (g.app (op ⦋0⦌) v.val) 0 = 1 := by
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
    exact (congr_arg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) hv).symm
  have h0 : SSet.yonedaEquiv g 0 = 1 := by
    have hv := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv g)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
    rw [Equiv.symm_apply_apply] at hv
    exact (congr_arg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) hv).symm.trans hg
  refine CommSq.HasLift.mk' ⟨SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0), ?_, ?_⟩
  · apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.ext
    intro j
    apply Fin.ext
    omega
  · change _ ≫ SSet.const _ = g
    rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    change (1 : Fin 2) = SSet.yonedaEquiv g j
    rw [← h0]
    apply le_antisymm (SSet.stdSimplex.monotone_apply _ (Fin.zero_le j))
    change SSet.yonedaEquiv g j ≤ SSet.yonedaEquiv g 0
    rw [h0]
    exact Fin.le_last _

-- The same inclusion has no lift over the right one-dimensional horn.
example : ¬ rightFibrations terminalVertexInclusion.{u} := by
  intro h
  let f : (Λ[1, 1] : SSet.{u}) ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have sq : CommSq f (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      terminalVertexInclusion (𝟙 (Δ[1] : SSet.{u})) := by
    constructor
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro s
    apply SSet.stdSimplex.ext
    intro j
    change (1 : Fin 2) = s.val j
    obtain ⟨k, hki, hk⟩ := (SSet.mem_horn_iff_notMem_range s.val 1).1 s.property
    have hk0 : k = 0 := by fin_cases k <;> simp_all
    have hcases : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> decide
    exact ((hcases (s.val j)).resolve_left (fun h0 ↦ hk ⟨j, h0.trans hk0.symm⟩)).symm
  have := h (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι
    (rightHornInclusions.intro 1 (by decide))
  have hv := ConcreteCategory.congr_hom (congr_app sq.fac_right (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  have h10 : (1 : Fin 2) = 0 :=
    congr_arg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) hv
  exact (by decide : (1 : Fin 2) ≠ 0) h10

end LeanFormalizations.Quasicategories
