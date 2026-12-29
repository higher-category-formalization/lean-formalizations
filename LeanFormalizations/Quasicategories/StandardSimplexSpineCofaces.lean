module

public import LeanFormalizations.Quasicategories.SimplexCoordinatesRestriction

/-!
# Consecutive edge images and endpoint cofaces of the finite spine

Cisinski, §3.7.3. The actual finite spine is the union of images of
consecutive edge maps. A simplex lies in it when its first and last
vertices differ by at most one. The endpoint coface injections preserve
this criterion, giving the restrictions used in the spine induction.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.SimplexCoordinate

/-- Cisinski §3.7.3. In positive dimension the actual spine is the union of
images of the ordinal maps taking 0 and 1 to consecutive vertices. -/
theorem spine_succ_eq_iSup_edge_ranges (n : ℕ) :
    spineSubcomplex.{u} (n + 1) =
      ⨆ i : Fin (n + 1), Subcomplex.range (stdSimplex.map (SimplexCategory.mkOfSucc i)) := by
  rw [spine_succ_eq]
  apply iSup_congr
  intro i
  rw [Subcomplex.range_eq_ofSimplex, SSet.yonedaEquiv_map,
    stdSimplex.face_eq_ofSimplex _ 1 (Fin.orderIsoPair i.castSucc i.succ (Fin.castSucc_lt_succ))]
  apply congrArg Subcomplex.ofSimplex
  apply stdSimplex.ext
  intro j
  fin_cases j <;> rfl

/-- A simplex of a positive-dimensional spine lies in a single consecutive
edge, equivalently its endpoint vertex indices differ by at most one. -/
theorem mem_spineSubcomplex_succ_iff {n d : ℕ} (s : (Δ[n + 1] : SSet.{u}) _⦋d⦌) :
    s ∈ (spineSubcomplex (n + 1)).obj (op ⦋d⦌) ↔
      (s (Fin.last d)).val ≤ (s 0).val + 1 := by
  rw [spine_succ_eq, Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    have h (j : Fin (d + 1)) : i.val ≤ (s j).val ∧ (s j).val ≤ i.val + 1 := by
      have hj := (stdSimplex.mem_face_iff _ _).1 hi j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj <;> rw [hj] <;> simp
    exact (h (Fin.last d)).2.trans (Nat.add_le_add_right (h 0).1 1)
  · intro h
    let i : Fin (n + 1) := ⟨min (s 0).val n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    refine ⟨i, (stdSimplex.mem_face_iff _ _).2 ?_⟩
    intro j
    have h₀ : (s 0).val ≤ (s j).val := stdSimplex.monotone_apply s (Fin.zero_le j)
    have h₁ : (s j).val ≤ (s (Fin.last d)).val := stdSimplex.monotone_apply s (Fin.le_last j)
    have h₂ := (s j).isLt
    have hi : i.val = min (s 0).val n := rfl
    have hv : (s j).val = i.val ∨ (s j).val = i.val + 1 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hv.imp Fin.ext (fun hj ↦ Fin.ext hj)

/-- Restricting the spine to the first coface gives the smaller spine. -/
theorem spineSubcomplex_preimage_delta_zero (n : ℕ) :
    (spineSubcomplex.{u} (n + 2)).preimage (stdSimplex.δ (0 : Fin (n + 3))) =
      spineSubcomplex (n + 1) := by
  ext ⟨d⟩ s
  induction d using SimplexCategory.rec with | _ d
  rw [Subcomplex.preimage_obj, Set.mem_preimage,
    mem_spineSubcomplex_succ_iff, mem_spineSubcomplex_succ_iff]
  have h (i : Fin (d + 1)) :
      ((stdSimplex.δ (0 : Fin (n + 3))).app (op ⦋d⦌) s) i =
        (0 : Fin (n + 3)).succAbove (s i) := rfl
  simp only [h, Fin.succAbove_zero, Fin.val_succ]
  omega

/-- Restricting the spine to the last coface gives the smaller spine. -/
theorem spineSubcomplex_preimage_delta_last (n : ℕ) :
    (spineSubcomplex.{u} (n + 2)).preimage (stdSimplex.δ (Fin.last (n + 2))) =
      spineSubcomplex (n + 1) := by
  ext ⟨d⟩ s
  induction d using SimplexCategory.rec with | _ d
  rw [Subcomplex.preimage_obj, Set.mem_preimage,
    mem_spineSubcomplex_succ_iff, mem_spineSubcomplex_succ_iff]
  have h (i : Fin (d + 1)) :
      ((stdSimplex.δ (Fin.last (n + 2))).app (op ⦋d⦌) s) i =
        (Fin.last (n + 2)).succAbove (s i) := rfl
  simp only [h, Fin.succAbove_last, Fin.val_castSucc]

end LeanFormalizations.Quasicategories.SimplexCoordinate
