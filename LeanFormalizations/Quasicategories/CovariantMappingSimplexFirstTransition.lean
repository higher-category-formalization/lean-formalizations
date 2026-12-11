module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexCategoricalEquivalence

import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Monomorphic first transitions for covariant mapping simplices

Factor the first transition by the simplicial boundary factorization and
replace its target. The resulting diagram maps to the original by a
pointwise categorical equivalence, giving the initial cofibration
reduction in the covariant form of
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L493-L501).
-/

open CategoryTheory MorphismProperty SSet

public section

universe u

namespace LeanFormalizations.Quasicategories

private theorem exists_firstTransition_factor {n : ℕ}
    (A : ComposableArrows SSet.{u} (n + 1)) :
    ∃ (B : ComposableArrows SSet.{u} (n + 1)) (η : B ⟶ A),
      Mono (B.map' 0 1) ∧ (monomorphisms SSet.{u}).rlp (η.app 1) ∧
        ∀ i : Fin (n + 2), i ≠ 1 → IsIso (η.app i) := by
  let M := monomorphisms SSet.{u}
  cases n with
  | zero =>
    let d := factorizationData M M.rlp (A.map' 0 1)
    let B := ComposableArrows.mk₁ d.i
    let η : B ⟶ A := ComposableArrows.homMk₁ (𝟙 _) d.p (by
      change d.i ≫ d.p = 𝟙 _ ≫ A.map' 0 1
      rw [d.fac, Category.id_comp])
    refine ⟨B, η, d.hi, d.hp, ?_⟩
    intro i hi
    have h : i = 0 := by
      fin_cases i
      · rfl
      · exact (hi rfl).elim
    subst i
    change IsIso (𝟙 (A.obj' 0))
    infer_instance
  | succ n =>
    let d := factorizationData M M.rlp (A.map' 0 1)
    let tail := A.δ₀.δ₀.precomp (d.p ≫ A.map' 1 2)
    let tailMap : tail ⟶ A.δ₀ := ComposableArrows.homMkSucc d.p (𝟙 _) (by
      change (d.p ≫ A.map' 1 2) ≫ 𝟙 _ = d.p ≫ A.map' 1 2
      rw [Category.comp_id])
    let B := tail.precomp d.i
    let η : B ⟶ A := ComposableArrows.homMkSucc (𝟙 _) tailMap (by
      change d.i ≫ d.p = 𝟙 _ ≫ A.map' 0 1
      rw [d.fac, Category.id_comp])
    refine ⟨B, η, d.hi, d.hp, ?_⟩
    rintro ⟨_ | _ | i, hi⟩ h
    · change IsIso (𝟙 (A.obj' 0))
      infer_instance
    · exact (h rfl).elim
    · change IsIso (𝟙 (A.obj' (i + 2)))
      infer_instance

/-- Replacing the target of the first transition makes that transition monic.
The comparison lifts against simplicial monomorphisms at every vertex,
is an isomorphism outside vertex one, and induces a categorical equivalence
on the actual covariant mapping simplices. -/
theorem exists_mono_firstTransition_covariantMappingSimplex {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u}) :
    ∃ (B : Fin (n + 2) ⥤ SSet.{u}) (η : B ⟶ A),
      Mono (B.map (homOfLE (Fin.zero_le (1 : Fin (n + 2))))) ∧
        (∀ i, (monomorphisms SSet.{u}).rlp (η.app i)) ∧
        (∀ i, i ≠ 1 → IsIso (η.app i)) ∧
        categoricalEquivalences (covariantMappingSimplexDiagramMap η) := by
  obtain ⟨B, η, hMono, hOne, hIso⟩ := exists_firstTransition_factor A
  have hLift (i : Fin (n + 2)) : (monomorphisms SSet.{u}).rlp (η.app i) := by
    by_cases h : i = 1
    · subst i
      exact hOne
    · let : IsIso (η.app i) := hIso i h
      exact (monomorphisms SSet.{u}).rlp_of_isIso _
  exact ⟨B, η, hMono, hLift, hIso, categoricalEquivalences_covariantMappingSimplexDiagramMap η
    (fun i ↦ categoricalEquivalence_of_rlp_monomorphisms (hLift i))⟩

end LeanFormalizations.Quasicategories
