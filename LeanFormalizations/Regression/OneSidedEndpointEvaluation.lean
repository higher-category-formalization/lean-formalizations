module

import LeanFormalizations.Quasicategories.LeftHornInitialPrism

open CategoryTheory BraidedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Cisinski345

open LeanFormalizations.Quasicategories SSet

section Tests

variable {X Y : SSet.{u}} (p : X ⟶ Y)

example (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (1 : Fin 2)) p) :
    leftFibrations p ↔ (monomorphisms SSet.{u}).rlp q.π :=
  leftFibrations_iff_initialEndpointComparison p q

example (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (0 : Fin 2)) p) :
    rightFibrations p ↔ (monomorphisms SSet.{u}).rlp q.π :=
  rightFibrations_iff_terminalEndpointComparison p q

example (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (1 : Fin 2)) p) :
    leftFibrations p ↔ (monomorphisms SSet.{u}).rlp (relativeEndpointEvaluation p 1 q) :=
  leftFibrations_iff_initialEvaluation p q

example (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (0 : Fin 2)) p) :
    rightFibrations p ↔ (monomorphisms SSet.{u}).rlp (relativeEndpointEvaluation p 0 q) :=
  rightFibrations_iff_terminalEvaluation p q

example (i : Fin 2) (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ i) p) :
    relativeEndpointEvaluation p i q ≫ pullback.fst p (endpointEvaluation i Y) =
      endpointEvaluation i X ∧
    relativeEndpointEvaluation p i q ≫ pullback.snd p (endpointEvaluation i Y) =
      (ihom (Δ[1] : SSet.{u})).map p :=
  ⟨relativeEndpointEvaluation_fst p i q, relativeEndpointEvaluation_snd p i q⟩

end Tests

/- These test-local fixtures reproduce the literal endpoint counterexamples
in existing #4175. The mounted LeftRightFibrations source already uses the
terminal-vertex left-fibration example; the initial-vertex case is dual.
They are not additional public API or a claim about the uncorrected print. -/
private def top : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
private def bottom : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)

private theorem top_left : leftFibrations top := by
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{0}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
      apply (SSet.mem_horn_iff_notMem_range _ i).2
      refine ⟨Fin.last (n + 1), hi.ne', ?_⟩
      rintro ⟨a, ha⟩
      have h := congr_arg Fin.val ha
      change (0 : ℕ) = n + 1 at h
      omega⟩
  have hg : (g.app (op ⦋0⦌) v.val) 0 = 1 := by
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
    exact (congr_arg (fun x : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ x 0) hv).symm
  have h0 : SSet.yonedaEquiv g 0 = 1 := by
    have hv := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv g)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
    rw [Equiv.symm_apply_apply] at hv
    exact (congr_arg (fun x : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ x 0) hv).symm.trans hg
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

private theorem bottom_right : rightFibrations bottom := by
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{0}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
      apply (SSet.mem_horn_iff_notMem_range _ i).2
      refine ⟨0, hi.ne, ?_⟩
      rintro ⟨a, ha⟩
      have h := congr_arg Fin.val ha
      change n + 1 = 0 at h
      omega⟩
  have hg : (g.app (op ⦋0⦌) v.val) 0 = 0 := by
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
    exact (congr_arg (fun x : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ x 0) hv).symm
  have hlast : SSet.yonedaEquiv g (Fin.last (n + 1)) = 0 := by
    have hv := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv g)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))
    rw [Equiv.symm_apply_apply] at hv
    exact (congr_arg (fun x : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ x 0) hv).symm.trans hg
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
    change (0 : Fin 2) = SSet.yonedaEquiv g j
    have hle : SSet.yonedaEquiv g j ≤ SSet.yonedaEquiv g (Fin.last (n + 1)) :=
      SSet.stdSimplex.monotone_apply _ (Fin.le_last j)
    rw [hlast] at hle
    exact le_antisymm (Fin.zero_le _) hle

private theorem top_not_right : ¬ rightFibrations top := by
  intro h
  let f : (Λ[1, 1] : SSet.{0}) ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have sq : CommSq f (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).ι
      top (𝟙 (Δ[1] : SSet.{0})) := by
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
  have := h (Λ[1, 1] : (Δ[1] : SSet.{0}).Subcomplex).ι
    (rightHornInclusions.intro 1 (by decide))
  have hv := ConcreteCategory.congr_hom (congr_app sq.fac_right (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  have h10 : (1 : Fin 2) = 0 :=
    congr_arg (fun x : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ x 0) hv
  exact (by decide : (1 : Fin 2) ≠ 0) h10

private theorem bottom_not_left : ¬ leftFibrations bottom := by
  intro h
  let f : (Λ[1, 0] : SSet.{0}) ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have sq : CommSq f (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex).ι
      bottom (𝟙 (Δ[1] : SSet.{0})) := by
    constructor
    apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro s
    apply SSet.stdSimplex.ext
    intro j
    change (0 : Fin 2) = s.val j
    obtain ⟨k, hki, hk⟩ := (SSet.mem_horn_iff_notMem_range s.val 0).1 s.property
    have hk1 : k = 1 := by fin_cases k <;> simp_all
    have hcases : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> decide
    exact ((hcases (s.val j)).resolve_right (fun h1 ↦ hk ⟨j, h1.trans hk1.symm⟩)).symm
  have := h (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex).ι
    (leftHornInclusions.intro 0 (by decide))
  have hv := ConcreteCategory.congr_hom (congr_app sq.fac_right (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm 1)
  have h01 : (0 : Fin 2) = 1 :=
    congr_arg (fun x : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ x 0) hv
  exact (by decide : (0 : Fin 2) ≠ 1) h01

/- Actual chosen pullback comparisons for both point inclusions in Δ[1].
Each corrected endpoint passes and the printed reversed endpoint fails. -/
example :
    let q0 := Functor.PullbackObjObj.ofHasPullback internalHom (stdSimplex.δ (1 : Fin 2)) top
    let q1 := Functor.PullbackObjObj.ofHasPullback internalHom (stdSimplex.δ (0 : Fin 2)) top
    (monomorphisms SSet.{0}).rlp (relativeEndpointEvaluation top 1 q0) ∧
      ¬ (monomorphisms SSet.{0}).rlp (relativeEndpointEvaluation top 0 q1) := by
  intro q0 q1
  exact ⟨(leftFibrations_iff_initialEvaluation top q0).1 top_left,
    fun h ↦ top_not_right ((rightFibrations_iff_terminalEvaluation top q1).2 h)⟩

example :
    let q0 := Functor.PullbackObjObj.ofHasPullback internalHom (stdSimplex.δ (1 : Fin 2)) bottom
    let q1 := Functor.PullbackObjObj.ofHasPullback internalHom (stdSimplex.δ (0 : Fin 2)) bottom
    ¬ (monomorphisms SSet.{0}).rlp (relativeEndpointEvaluation bottom 1 q0) ∧
      (monomorphisms SSet.{0}).rlp (relativeEndpointEvaluation bottom 0 q1) := by
  intro q0 q1
  exact ⟨fun h ↦ bottom_not_left ((leftFibrations_iff_initialEvaluation bottom q0).2 h),
    (rightFibrations_iff_terminalEvaluation bottom q1).1 bottom_right⟩

end LeanFormalizations.Cisinski345
