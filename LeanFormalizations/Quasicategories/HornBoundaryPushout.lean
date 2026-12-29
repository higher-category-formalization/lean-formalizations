module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import LeanFormalizations.Quasicategories.SubcomplexRangePushout
import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection

/-!
# Attaching the missing face of a horn

Generalize the last-face computation of FilteredRightFibrationInitialFiber
to arbitrary indices. The relative terminal lift needs the penultimate face.

Mathlib [horns](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Horn.lean#L28-L67)
and [boundaries](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L40-L67)
by Johan Commelin, Kim Morrison, Adam Topaz and (for horns) Joël Riou
(copyright (c) 2021 Kim Morrison), and [finite ordinal complements](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Fin/SuccPred.lean#L661-L669)
by Eric Rodriguez (copyright (c) 2022). All rights reserved. Mathlib is
licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {n : ℕ} (i : Fin (n + 2))

theorem horn_sup_face :
    horn.{u} (n + 1) i ⊔ stdSimplex.face {i}ᶜ = boundary (n + 1) := by
  refine le_antisymm (sup_le ?_ (face_singleton_compl_le_boundary i)) ?_
  · rw [horn_eq_iSup]
    exact iSup_le fun j ↦ face_singleton_compl_le_boundary j.val
  · rw [boundary_eq_iSup]
    apply iSup_le
    intro j
    by_cases h : j = i
    · subst j
      exact le_sup_right
    · exact le_sup_of_le_left (face_le_horn j i h)

theorem horn_preimage_missing :
    (horn.{u} (n + 1) i).preimage (stdSimplex.δ i) = boundary n := by
  have e : horn.{u} (n + 1) i = ⨆ j : Fin (n + 1), stdSimplex.face {i.succAbove j}ᶜ := by
    refine le_antisymm ?_ (iSup_le fun j ↦ face_le_horn _ _ (Fin.succAbove_ne _ _))
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨k, hk⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show k ≠ i from hk)
    exact le_iSup (fun j ↦ stdSimplex.face.{u} {i.succAbove j}ᶜ) j
  rw [e, Subcomplex.preimage_iSup, boundary_eq_iSup]
  exact iSup_congr (preimage_face_delta i)

/-- The boundary of the missing face sits in the horn. -/
@[expose] def missingFaceBoundary : (∂Δ[n] : SSet.{u}) ⟶ Λ[n + 1, i] :=
  (horn (n + 1) i).lift ((boundary n).ι ≫ stdSimplex.δ i) (by
    rw [← Subcomplex.image_eq_range, ← horn_preimage_missing i, image_preimage_eq_inf_range]
    exact inf_le_left)

@[expose] def hornBoundaryInclusion : (Λ[n + 1, i] : SSet.{u}) ⟶ ∂Δ[n + 1] :=
  Subcomplex.homOfLE (horn_sup_face i ▸ le_sup_left)

@[reassoc] theorem missingFaceBoundary_comp :
    missingFaceBoundary.{u} i ≫ (horn (n + 1) i).ι = (boundary n).ι ≫ stdSimplex.δ i := rfl

@[reassoc] theorem hornBoundaryInclusion_comp :
    hornBoundaryInclusion.{u} i ≫ (boundary (n + 1)).ι = (horn (n + 1) i).ι := rfl

/-- Gluing along the entire boundary of the missing face yields exactly
the standard boundary, at every index including both outer horns. -/
theorem hornBoundary_isPushout :
    IsPushout (missingFaceBoundary.{u} i) (boundary n).ι
      (hornBoundaryInclusion i) (boundary.ι i) := by
  let a := (horn.{u} (n + 1) i).ι
  let b := stdSimplex.{u}.δ i
  have w : CommSq (missingFaceBoundary i) (boundary n).ι a b := ⟨missingFaceBoundary_comp i⟩
  have : Mono (missingFaceBoundary i ≫ a) := by rw [w.w]; infer_instance
  have ha : Subcomplex.range a = horn (n + 1) i := Subfunctor.range_ι _
  have hs : Subcomplex.range a ⊔ Subcomplex.range b = boundary (n + 1) := by
    rw [ha, show Subcomplex.range b = _ from stdSimplex.range_δ _]
    exact horn_sup_face i
  apply Subcomplex.isPushout_of_range_sup_inf w hs
  rw [w.w, ha, ← image_preimage_eq_inf_range, horn_preimage_missing, Subcomplex.image_eq_range]

end LeanFormalizations.Quasicategories
