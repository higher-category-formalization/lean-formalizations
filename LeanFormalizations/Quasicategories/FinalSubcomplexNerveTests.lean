module

import LeanFormalizations.Quasicategories.FinalSubcomplexNerve
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.RightConeSeparatedLabels

/-! Ordinary-import regression for a strict triangle in three nested right cones. -/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev E := simplicialJoin P P
private abbrev T := simplicialJoin E P
private abbrev K := simplicialJoin T P

private abbrev e₀ : P ⟶ E := simplicialJoinInl _ _
private abbrev e₁ : E ⟶ T := simplicialJoinInl _ _
private abbrev e₂ : T ⟶ K := simplicialJoinInl _ _

private def stage : Fin 3 → K.Subcomplex :=
  ![Subcomplex.range (e₀ ≫ e₁ ≫ e₂), Subcomplex.range (e₁ ≫ e₂), Subcomplex.range e₂]

private theorem stage_monotone : Monotone stage := by
  apply Fin.monotone_iff_le_succ.2
  intro i
  fin_cases i
  · intro d y hy
    obtain ⟨v, rfl⟩ := hy
    exact ⟨e₀.app d v, rfl⟩
  · intro d y hy
    obtain ⟨v, rfl⟩ := hy
    exact ⟨e₁.app d v, rfl⟩

private def chosen : (i : Fin 3) → (stage i : SSet.{0}) _⦋0⦌ :=
  Fin.cases ((Subcomplex.toRange (e₀ ≫ e₁ ≫ e₂)).app _ (stdSimplex.obj₀Equiv.symm 0))
    (Fin.cases ((Subcomplex.toRange (e₁ ≫ e₂)).app _ (rightConeApex P))
      (Fin.cases ((Subcomplex.toRange e₂).app _ (rightConeApex E)) (fun i ↦ Fin.elim0 i)))

private theorem chosen_final (i : Fin 3) : IsFinal (stage i) (chosen i) := by
  have : Mono e₀ := mono_rightConeInclusion P
  have : Mono e₁ := mono_rightConeInclusion E
  have : Mono e₂ := mono_rightConeInclusion T
  fin_cases i
  · have h : IsFinal P (stdSimplex.obj₀Equiv.symm 0) := by
      intro n f _
      exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact h.map_iso (asIso (Subcomplex.toRange (e₀ ≫ e₁ ≫ e₂)))
  · exact isFinal_rightConeRangeApex (e₁ ≫ e₂)
  · exact isFinal_rightConeRangeApex e₂

private theorem last_not_in_middle : (chosen 2).val ∉ (stage 1).obj (op ⦋0⦌) := by
  rintro ⟨v, hv⟩
  have : Mono e₂ := mono_rightConeInclusion T
  have hv' : e₁.app (op ⦋0⦌) v = rightConeApex E := injective_of_mono (e₂.app _) hv
  exact rightCone_apex_not_old E (stdSimplex.obj₀Equiv.symm 0) ⟨v, hv'⟩

private abbrev chain : (nerve (Fin 3)) _⦋2⦌ :=
  .mk₂ (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide))

example : ∃ j : nerve (Fin 3) ⟶ K,
    (∀ i : Fin 3, j.app (op ⦋0⦌) (.mk₀ i) = (chosen i).val) ∧
    j.app (op ⦋2⦌) chain ∈ (stage 2).obj (op ⦋2⦌) ∧
    j.app (op ⦋1⦌) ((nerve (Fin 3)).δ 0 chain) ∈ (stage 2).obj (op ⦋1⦌) ∧
    j.app (op ⦋1⦌) ((nerve (Fin 3)).δ 1 chain) ∈ (stage 2).obj (op ⦋1⦌) ∧
    j.app (op ⦋1⦌) ((nerve (Fin 3)).δ 2 chain) ∈ (stage 1).obj (op ⦋1⦌) ∧
    j.app (op ⦋2⦌) ((nerve (Fin 3)).σ 1 ((nerve (Fin 3)).δ 2 chain)) ∈
      (stage 1).obj (op ⦋2⦌) ∧
    j.app (op ⦋0⦌) (.mk₀ 2) ∉ (stage 1).obj (op ⦋0⦌) := by
  obtain ⟨j, hVertex, hStage⟩ :=
    exists_nerve_map_of_final_subcomplexes stage stage_monotone chosen chosen_final
  refine ⟨j, hVertex, hStage 2 chain, ?_, ?_, ?_, ?_, ?_⟩
  · let s := (nerve (Fin 3)).δ 0 chain
    have hLast : s.obj (Fin.last 1) = 2 := rfl
    rw [← hLast]
    exact hStage 1 s
  · let s := (nerve (Fin 3)).δ 1 chain
    have hLast : s.obj (Fin.last 1) = 2 := rfl
    rw [← hLast]
    exact hStage 1 s
  · let s := (nerve (Fin 3)).δ 2 chain
    have hLast : s.obj (Fin.last 1) = 1 := rfl
    rw [← hLast]
    exact hStage 1 s
  · let s := (nerve (Fin 3)).σ 1 ((nerve (Fin 3)).δ 2 chain)
    have hLast : s.obj (Fin.last 2) = 1 := rfl
    rw [← hLast]
    exact hStage 2 s
  · rw [hVertex]
    exact last_not_in_middle

end

end LeanFormalizations.Quasicategories
