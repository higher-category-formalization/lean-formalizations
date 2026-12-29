module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# Generalized inner horns of standard simplices

Cisinski, *Higher Categories and Homotopical Algebra*, Lemma 3.7.5.
A union of cofaces is inner anodyne if two of the included cofaces
lie on either side of an omitted coface. Adjoining a further coface
is a pushout of the corresponding generalized horn in that coface.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The union of the cofaces of the standard simplex except the ones indexed by `S`. -/
@[expose]
def generalizedHorn (n : ℕ) (S : Finset (Fin (n + 1))) : (Δ[n] : SSet.{u}).Subcomplex :=
  ⨆ j : {j : Fin (n + 1) // j ∉ S}, stdSimplex.face {j.val}ᶜ

/-- Omitting one coface gives the ordinary horn with the same index. -/
theorem generalizedHorn_singleton (n : ℕ) (b : Fin (n + 1)) :
    generalizedHorn.{u} n {b} = horn n b := by
  rw [horn_eq_iSup]
  unfold generalizedHorn
  apply le_antisymm
  · apply iSup_le
    intro j
    exact le_iSup (fun k : ({b}ᶜ : Set (Fin (n + 1))) ↦ stdSimplex.face.{u} {k.val}ᶜ)
      ⟨j.val, fun h ↦ j.property (Finset.mem_singleton.2 (Set.mem_singleton_iff.1 h))⟩
  · apply iSup_le
    intro j
    exact le_iSup (fun k : {k : Fin (n + 1) // k ∉ ({b} : Finset (Fin (n + 1)))} ↦
      stdSimplex.face.{u} {k.val}ᶜ)
      ⟨j.val, fun h ↦ j.property (Set.mem_singleton_iff.2 (Finset.mem_singleton.1 h))⟩

/-- Erasing an omitted index adjoins exactly the coface at that index. -/
theorem generalizedHorn_erase {n : ℕ} {S : Finset (Fin (n + 1))} (i : Fin (n + 1)) :
    generalizedHorn.{u} n (S.erase i) = generalizedHorn n S ⊔ stdSimplex.face {i}ᶜ := by
  unfold generalizedHorn
  apply le_antisymm
  · apply iSup_le
    rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst j
      exact le_sup_right
    · apply le_sup_of_le_left
      exact le_iSup (fun k : {k : Fin (n + 1) // k ∉ S} ↦ stdSimplex.face.{u} {k.val}ᶜ)
        ⟨j, fun hS ↦ hj (Finset.mem_erase.2 ⟨h, hS⟩)⟩
  · apply sup_le
    · apply iSup_le
      rintro ⟨j, hj⟩
      exact le_iSup (fun k : {k : Fin (n + 1) // k ∉ S.erase i} ↦ stdSimplex.face.{u} {k.val}ᶜ)
        ⟨j, fun hS ↦ hj (Finset.mem_of_mem_erase hS)⟩
    · exact le_iSup (fun k : {k : Fin (n + 1) // k ∉ S.erase i} ↦ stdSimplex.face.{u} {k.val}ᶜ)
        ⟨i, Finset.notMem_erase _ _⟩

/-- Restrict the union to an omitted coface. Omission is pulled back
along the vertex injection, so the restriction is again a generalized horn. -/
theorem generalizedHorn_preimage_delta {n : ℕ} {S : Finset (Fin (n + 2))} {i : Fin (n + 2)}
    (hi : i ∈ S) :
    (generalizedHorn.{u} (n + 1) S).preimage (stdSimplex.δ i) =
      generalizedHorn n (Finset.univ.filter fun j ↦ i.succAbove j ∈ S) := by
  let T : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ i.succAbove j ∈ S
  change (generalizedHorn (n + 1) S).preimage (stdSimplex.δ i) = generalizedHorn n T
  unfold generalizedHorn
  rw [Subcomplex.preimage_iSup]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨j, hj⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (fun e : j = i ↦ hj (e.symm ▸ hi))
    rw [preimage_face_delta]
    exact le_iSup (fun j : {j : Fin (n + 1) // j ∉ T} ↦ stdSimplex.face.{u} {j.val}ᶜ)
      ⟨k, by simpa [T] using hj⟩
  · apply iSup_le
    rintro ⟨k, hk⟩
    have hk' : i.succAbove k ∉ S := by simpa [T] using hk
    rw [← preimage_face_delta.{u} i k]
    exact le_iSup (fun j : {j : Fin (n + 2) // j ∉ S} ↦
      (stdSimplex.face.{u} {j.val}ᶜ).preimage (stdSimplex.δ i)) ⟨i.succAbove k, hk'⟩

/-- Adjoining the range of a monomorphism to a subcomplex is inner anodyne
when its pullback to the source of that monomorphism is inner anodyne. -/
theorem innerAnodyneExtensions_adjoin_range {X Y : SSet.{u}} (B : Y.Subcomplex)
    (f : X ⟶ Y) [Mono f]
    (h : innerAnodyneExtensions (B.preimage f).ι) :
    innerAnodyneExtensions
      (Subcomplex.homOfLE (S₁ := B) (S₂ := B ⊔ Subcomplex.range f) le_sup_left) := by
  let C := B ⊔ Subcomplex.range f
  have w : CommSq (B.preimage f).ι (B.fromPreimage f) f B.ι :=
    ⟨(B.fromPreimage_ι f).symm⟩
  have hr : Subcomplex.range B.ι = B := Subfunctor.range_ι B
  have hsup : Subcomplex.range f ⊔ Subcomplex.range B.ι = C := by
    rw [hr, sup_comm]
  have hinf : Subcomplex.range f ⊓ Subcomplex.range B.ι =
      Subcomplex.range ((B.preimage f).ι ≫ f) := by
    rw [hr, inf_comm, ← image_preimage_eq_inf_range, Subcomplex.image_eq_range]
  have po := Subcomplex.isPushout_of_range_sup_inf w hsup hinf
  have he : C.lift B.ι (hsup ▸ le_sup_right) =
      Subcomplex.homOfLE (S₁ := B) (S₂ := C) le_sup_left :=
    (cancel_mono C.ι).1 (by simp)
  rw [← he]
  exact innerAnodyneExtensions.of_isPushout po.flip h

/-- Cisinski 3.7.5. If two of the included cofaces are separated by an
omitted coface, the actual generalized horn inclusion is inner anodyne.
The ordered triple of indices forces the dimension to be at least two. -/
theorem innerAnodyneExtensions_generalizedHorn (n : ℕ) (S : Finset (Fin (n + 1)))
    (h : ∃ a b c, a < b ∧ b < c ∧ a ∉ S ∧ b ∈ S ∧ c ∉ S) :
    innerAnodyneExtensions (generalizedHorn.{u} n S).ι := by
  revert S
  refine Nat.strongRecOn n ?_
  intro d ih
  cases d with
  | zero =>
    intro S h
    obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ := h
    have hab' : a.val < b.val := hab
    have hb' := b.isLt
    omega
  | succ d =>
    intro S
    refine Finset.strongInductionOn S ?_
    intro S smaller h
    obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ := h
    by_cases hS : S = {b}
    · rw [hS, generalizedHorn_singleton]
      exact innerAnodyneExtensions.horn_ι ((Fin.zero_le a).trans_lt hab)
        (hbc.trans_le (Fin.le_last c))
    have hi : ∃ i ∈ S, i ≠ b := by
      by_contra! hn
      exact hS (Finset.eq_singleton_iff_unique_mem.2 ⟨hb, hn⟩)
    obtain ⟨i, hi, hib⟩ := hi
    let T : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ i.succAbove j ∈ S
    obtain ⟨a', hA⟩ := Fin.exists_succAbove_eq (fun e : a = i ↦ ha (e.symm ▸ hi))
    obtain ⟨b', hB⟩ := Fin.exists_succAbove_eq hib.symm
    obtain ⟨c', hC⟩ := Fin.exists_succAbove_eq (fun e : c = i ↦ hc (e.symm ▸ hi))
    have hT : ∃ a b c, a < b ∧ b < c ∧ a ∉ T ∧ b ∈ T ∧ c ∉ T := by
      refine ⟨a', b', c', (Fin.succAbove_lt_succAbove_iff (p := i)).1 ?_,
        (Fin.succAbove_lt_succAbove_iff (p := i)).1 ?_, ?_, ?_, ?_⟩
      · rwa [hA, hB]
      · rwa [hB, hC]
      · simpa [T, hA] using ha
      · simpa [T, hB] using hb
      · simpa [T, hC] using hc
    have hpre : innerAnodyneExtensions
        ((generalizedHorn.{u} (d + 1) S).preimage (stdSimplex.δ i)).ι := by
      rw [generalizedHorn_preimage_delta hi]
      exact ih d (Nat.lt_succ_self d) T hT
    have hadd := innerAnodyneExtensions_adjoin_range (generalizedHorn.{u} (d + 1) S)
      (stdSimplex.δ i) hpre
    have hsup : generalizedHorn.{u} (d + 1) S ⊔ Subcomplex.range (stdSimplex.δ i) =
        generalizedHorn (d + 1) (S.erase i) := by
      rw [stdSimplex.range_δ, generalizedHorn_erase i]
    have hrest : innerAnodyneExtensions (generalizedHorn.{u} (d + 1) (S.erase i)).ι :=
      smaller _ (Finset.erase_ssubset hi)
        ⟨a, b, c, hab, hbc, fun ha' ↦ ha (Finset.mem_of_mem_erase ha'),
          Finset.mem_erase.2 ⟨hib.symm, hb⟩, fun hc' ↦ hc (Finset.mem_of_mem_erase hc')⟩
    have hrest' : innerAnodyneExtensions
        (generalizedHorn.{u} (d + 1) S ⊔ Subcomplex.range (stdSimplex.δ i)).ι :=
      hsup.symm ▸ hrest
    have e : Subcomplex.homOfLE (S₁ := generalizedHorn.{u} (d + 1) S)
          (S₂ := generalizedHorn (d + 1) S ⊔ Subcomplex.range (stdSimplex.δ i)) le_sup_left ≫
        (generalizedHorn (d + 1) S ⊔ Subcomplex.range (stdSimplex.δ i)).ι =
          (generalizedHorn (d + 1) S).ι := Subcomplex.homOfLE_ι _
    rw [← e]
    exact innerAnodyneExtensions.comp_mem _ _ hadd hrest'

end LeanFormalizations.Quasicategories
