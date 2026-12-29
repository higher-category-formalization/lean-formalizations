module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.GeneralizedInnerHorns
public import LeanFormalizations.Quasicategories.StandardSimplexSpineCofaces

import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection

/-!
# Finite spines are inner anodyne

Cisinski, Proposition 3.7.4. First adjoin an endpoint coface to the spine.
The union is inner anodyne by induction, comparing its overlap with the
opposite coface and the union of the two endpoint cofaces. Then adjoining
the endpoint coface to the spine is itself inner anodyne by induction.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.SimplexCoordinate

private theorem generalizedHorn_two_endpoint_faces (n : ℕ) :
    generalizedHorn.{u} (n + 2) ({0, Fin.last (n + 2)} : Finset (Fin (n + 3)))ᶜ =
      stdSimplex.face {0}ᶜ ⊔ stdSimplex.face {Fin.last (n + 2)}ᶜ := by
  let S : Finset (Fin (n + 3)) := ({0, Fin.last (n + 2)} : Finset (Fin (n + 3)))ᶜ
  change generalizedHorn (n + 2) S = _
  unfold generalizedHorn
  apply le_antisymm
  · apply iSup_le
    rintro ⟨j, hj⟩
    have hmem : j ∈ ({0, Fin.last (n + 2)} : Finset (Fin (n + 3))) := by
      simpa only [S, Finset.mem_compl, not_not] using hj
    have hj' : j = 0 ∨ j = Fin.last (n + 2) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    change stdSimplex.face {j}ᶜ ≤ _
    rcases hj' with h | h
    · rw [h]
      exact le_sup_left
    · rw [h]
      exact le_sup_right
  · apply sup_le
    · exact le_iSup (fun j : {j : Fin (n + 3) // j ∉ S} ↦ stdSimplex.face.{u} {j.val}ᶜ)
        ⟨0, by simp [S]⟩
    · exact le_iSup (fun j : {j : Fin (n + 3) // j ∉ S} ↦ stdSimplex.face.{u} {j.val}ᶜ)
        ⟨Fin.last (n + 2), by simp [S]⟩

private theorem innerAnodyneExtensions_two_endpoint_faces (n : ℕ) :
    innerAnodyneExtensions
      (stdSimplex.face.{u} {0}ᶜ ⊔ stdSimplex.face {Fin.last (n + 2)}ᶜ).ι := by
  rw [← generalizedHorn_two_endpoint_faces]
  refine innerAnodyneExtensions_generalizedHorn (n + 2) _ ⟨0, 1, Fin.last (n + 2),
    ?_, ?_, by simp, ?_, by simp⟩
  · exact Fin.zero_lt_one
  · rw [Fin.lt_def, Fin.val_one, Fin.val_last]
    omega
  · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have e := congrArg Fin.val h
      simp only [Fin.val_one, Fin.val_zero] at e
      omega
    · intro h
      have e := congrArg Fin.val h
      simp only [Fin.val_one, Fin.val_last] at e
      omega

private theorem spine_le_two_endpoint_faces (n : ℕ) :
    spineSubcomplex.{u} (n + 2) ≤
      stdSimplex.face {0}ᶜ ⊔ stdSimplex.face {Fin.last (n + 2)}ᶜ := by
  rw [spine_succ_eq]
  apply iSup_le
  intro j
  by_cases hj : j = 0
  · apply le_sup_of_le_right
    rw [stdSimplex.face_le_face_iff]
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_compl] at hk ⊢
    rcases hk with hk | hk
    · intro e
      have hv := congrArg Fin.val (hk.symm.trans e)
      simp only [hj, Fin.val_castSucc, Fin.val_zero, Fin.val_last] at hv
      omega
    · intro e
      have hv := congrArg Fin.val (hk.symm.trans e)
      simp only [hj, Fin.val_succ, Fin.val_zero, Fin.val_last] at hv
      omega
  · apply le_sup_of_le_left
    rw [stdSimplex.face_le_face_iff]
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_compl] at hk ⊢
    rcases hk with hk | hk
    · intro e
      apply hj
      apply Fin.ext
      simpa only [Fin.val_castSucc, Fin.val_zero] using congrArg Fin.val (hk.symm.trans e)
    · intro e
      have hv := congrArg Fin.val (hk.symm.trans e)
      simp only [Fin.val_succ, Fin.val_zero] at hv
      omega

private theorem spine_two_eq_endpoint_faces :
    spineSubcomplex.{u} 2 = stdSimplex.face {(0 : Fin 3)}ᶜ ⊔ stdSimplex.face {Fin.last 2}ᶜ := by
  apply le_antisymm (spine_le_two_endpoint_faces 0)
  rw [spine_succ_eq 1]
  have h₀ : stdSimplex.face.{u} {((0 : Fin 2).castSucc), (0 : Fin 2).succ} =
      stdSimplex.face {Fin.last 2}ᶜ := congrArg stdSimplex.face (by decide)
  have h₁ : stdSimplex.face.{u} {((1 : Fin 2).castSucc), (1 : Fin 2).succ} =
      stdSimplex.face {(0 : Fin 3)}ᶜ := congrArg stdSimplex.face (by decide)
  exact sup_le
    (h₁ ▸ le_iSup (fun j : Fin 2 ↦ stdSimplex.face.{u} {j.castSucc, j.succ}) 1)
    (h₀ ▸ le_iSup (fun j : Fin 2 ↦ stdSimplex.face.{u} {j.castSucc, j.succ}) 0)

private theorem innerAnodyneExtensions_of_preimage_and_sup {X Y : SSet.{u}}
    (B : Y.Subcomplex) (f : X ⟶ Y) [Mono f]
    (h₀ : innerAnodyneExtensions (B.preimage f).ι)
    (h₁ : innerAnodyneExtensions (B ⊔ Subcomplex.range f).ι) :
    innerAnodyneExtensions B.ι := by
  rw [← Subcomplex.homOfLE_ι
    (show B ≤ B ⊔ Subcomplex.range f from le_sup_left)]
  exact innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions_adjoin_range B f h₀) h₁

private theorem innerAnodyneExtensions_spine_sup_last_face (n : ℕ) :
    innerAnodyneExtensions (spineSubcomplex.{u} (n + 2) ⊔
      stdSimplex.face {Fin.last (n + 2)}ᶜ).ι := by
  induction n with
  | zero =>
    have hLast : stdSimplex.face.{u} {Fin.last 2}ᶜ ≤ spineSubcomplex 2 := by
      rw [spine_two_eq_endpoint_faces]
      exact le_sup_right
    rw [sup_eq_left.mpr hLast, spine_two_eq_endpoint_faces]
    exact innerAnodyneExtensions_two_endpoint_faces 0
  | succ n ih =>
    let B := spineSubcomplex.{u} (n + 3) ⊔ stdSimplex.face {Fin.last (n + 3)}ᶜ
    let f := stdSimplex.δ (0 : Fin (n + 4))
    have hpre : B.preimage f = spineSubcomplex (n + 2) ⊔
        stdSimplex.face {Fin.last (n + 2)}ᶜ := by
      dsimp only [B, f]
      rw [Subcomplex.preimage_max, spineSubcomplex_preimage_delta_zero]
      have hLast : (0 : Fin (n + 4)).succAbove (Fin.last (n + 2)) = Fin.last (n + 3) := by simp
      rw [← hLast, preimage_face_delta]
    have hsup : B ⊔ Subcomplex.range f =
        stdSimplex.face {0}ᶜ ⊔ stdSimplex.face {Fin.last (n + 3)}ᶜ := by
      dsimp only [B, f]
      rw [stdSimplex.range_δ]
      exact le_antisymm
        (sup_le (sup_le (spine_le_two_endpoint_faces (n + 1)) le_sup_right) le_sup_left)
        (sup_le le_sup_right (le_sup_of_le_left le_sup_right))
    exact innerAnodyneExtensions_of_preimage_and_sup B f (hpre.symm ▸ ih)
      (hsup.symm ▸ innerAnodyneExtensions_two_endpoint_faces (n + 1))

/-- Cisinski 3.7.4. The literal finite spine inclusion is inner anodyne
in every dimension at least two. -/
theorem innerAnodyneExtensions_spineSubcomplex (n : ℕ) :
    innerAnodyneExtensions (spineSubcomplex.{u} (n + 2)).ι := by
  induction n with
  | zero =>
    rw [spine_two_eq_endpoint_faces]
    exact innerAnodyneExtensions_two_endpoint_faces 0
  | succ n ih =>
    let B := spineSubcomplex.{u} (n + 3)
    let f := stdSimplex.δ (Fin.last (n + 3))
    have hpre : B.preimage f = spineSubcomplex (n + 2) :=
      spineSubcomplex_preimage_delta_last (n + 1)
    have hsup : innerAnodyneExtensions (B ⊔ Subcomplex.range f).ι := by
      dsimp only [B, f]
      rw [stdSimplex.range_δ]
      exact innerAnodyneExtensions_spine_sup_last_face (n + 1)
    exact innerAnodyneExtensions_of_preimage_and_sup B f (hpre.symm ▸ ih) hsup

/-- The finite spine inclusion is a weak categorical equivalence. -/
theorem categoricalEquivalences_spineSubcomplex (n : ℕ) :
    categoricalEquivalences (spineSubcomplex.{u} (n + 2)).ι :=
  (innerAnodyneExtensions_spineSubcomplex n).categoricalEquivalence

end LeanFormalizations.Quasicategories.SimplexCoordinate
