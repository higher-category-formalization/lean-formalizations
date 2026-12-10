module

public import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection
public import LeanFormalizations.Quasicategories.SubcomplexRangePushout
public import LeanFormalizations.Quasicategories.SuffixPointJoinHorn
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# The pushout presenting an appended point-join horn

A horn joined with an appended point and its full base glue along the
original horn. This is the pushout used to extend the join-map description
of right mapping simplicial sets in Lurie, *Higher Topos Theory*, §1.2.2.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private noncomputable abbrev joinedHornMap {n : ℕ} (i : Fin (n + 2)) :
    simplicialJoin (Λ[n + 1, i] : SSet.{u}) Δ[0] ⟶ Δ[n + 2] :=
  simplicialJoinBifunctor.map ((SSet.horn (n + 1) i).ι ×ₘ 𝟙 Δ[0]) ≫
    (simplicialJoinStdIso (n + 1) 0).hom

private theorem joinedHornMap_sup_base {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range (joinedHornMap.{u} i) ⊔
      SSet.Subcomplex.range (SSet.stdSimplex.δ (Fin.last (n + 2))) =
    SSet.horn (n + 2) i.castSucc := by
  simpa only [suffixPointJoinStdIso_base] using suffixPointJoinHorn_sup_base.{u} i

private theorem joinedHornMap_preimage_base {n : ℕ} (i : Fin (n + 2)) :
    (SSet.Subcomplex.range (joinedHornMap.{u} i)).preimage
      (SSet.stdSimplex.δ (Fin.last (n + 2))) = SSet.horn (n + 1) i := by
  unfold joinedHornMap
  rw [suffixPointJoinHorn_image, SSet.Subcomplex.preimage_iSup, SSet.horn_eq_iSup]
  apply iSup_congr
  intro j
  simpa only [Fin.succAbove_last] using preimage_face_delta.{u} (Fin.last (n + 2)) j.val

private theorem joinedHornMap_inf_base {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range (joinedHornMap.{u} i) ⊓
      SSet.Subcomplex.range (SSet.stdSimplex.δ (Fin.last (n + 2))) =
    SSet.Subcomplex.range ((SSet.horn (n + 1) i).ι ≫ SSet.stdSimplex.δ (Fin.last (n + 2))) := by
  rw [← image_preimage_eq_inf_range, joinedHornMap_preimage_base, SSet.Subcomplex.image_eq_range]

/-- The joined horn maps into the enlarged horn via the actual standard-simplex comparison. -/
noncomputable def suffixPointJoinHornToHorn {n : ℕ} (i : Fin (n + 2)) :
    simplicialJoin (Λ[n + 1, i] : SSet.{u}) Δ[0] ⟶ Λ[n + 2, i.castSucc] :=
  (SSet.horn (n + 2) i.castSucc).lift (joinedHornMap i) (joinedHornMap_sup_base i ▸ le_sup_left)

/-- The full base maps into the enlarged horn by the last coface. -/
def suffixPointJoinBaseToHorn {n : ℕ} (i : Fin (n + 2)) :
    (Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 2, i.castSucc] :=
  (SSet.horn (n + 2) i.castSucc).lift (SSet.stdSimplex.δ (Fin.last (n + 2)))
    (joinedHornMap_sup_base i ▸ le_sup_right)

@[reassoc]
theorem suffixPointJoinHornToHorn_ι {n : ℕ} (i : Fin (n + 2)) :
    suffixPointJoinHornToHorn.{u} i ≫ (SSet.horn (n + 2) i.castSucc).ι =
      simplicialJoinBifunctor.map ((SSet.horn (n + 1) i).ι ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso (n + 1) 0).hom :=
  SSet.Subcomplex.lift_ι _ _

@[reassoc]
theorem suffixPointJoinBaseToHorn_ι {n : ℕ} (i : Fin (n + 2)) :
    suffixPointJoinBaseToHorn.{u} i ≫ (SSet.horn (n + 2) i.castSucc).ι =
      SSet.stdSimplex.δ (Fin.last (n + 2)) :=
  SSet.Subcomplex.lift_ι _ _

/-- The enlarged horn is the pushout of the appended point-join horn and
the full base along the original horn inclusion. -/
theorem suffixPointJoinHorn_isPushout {n : ℕ} (i : Fin (n + 2)) :
    IsPushout (simplicialJoinInl (Λ[n + 1, i] : SSet.{u}) Δ[0]) (SSet.horn (n + 1) i).ι
      (suffixPointJoinHornToHorn i) (suffixPointJoinBaseToHorn i) := by
  have : Mono (joinedHornMap.{u} i) := by
    unfold joinedHornMap
    let := simplicialJoin_map_mono (SSet.horn (n + 1) i).ι (𝟙 (Δ[0] : SSet.{u}))
    infer_instance
  have w : CommSq (simplicialJoinInl (Λ[n + 1, i] : SSet.{u}) Δ[0]) (SSet.horn (n + 1) i).ι
      (joinedHornMap.{u} i) (SSet.stdSimplex.δ (Fin.last (n + 2))) := by
    refine ⟨?_⟩
    unfold joinedHornMap
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, suffixPointJoinStdIso_base]
  have : Mono (simplicialJoinInl (Λ[n + 1, i] : SSet.{u}) Δ[0] ≫ joinedHornMap.{u} i) := by
    rw [w.w]
    infer_instance
  exact SSet.Subcomplex.isPushout_of_range_sup_inf w (joinedHornMap_sup_base i) (by
    rw [w.w]
    exact joinedHornMap_inf_base i)

end LeanFormalizations.Quasicategories
