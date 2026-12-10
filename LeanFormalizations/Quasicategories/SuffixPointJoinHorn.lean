module

public import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

/-!
# The horn obtained by appending a point

The image of the right join of a positive-dimensional horn with a point,
together with its base, is the corresponding horn in one higher dimension.
This calculation identifies the source of the lifting problem for right
mapping simplicial sets. See Lurie, *Higher Topos Theory*, §1.2.2 and
Definition 1.2.8.1.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

/-- Appending a point takes the base inclusion to the last coface. -/
theorem suffixPointJoinStdIso_base (n : ℕ) :
    simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom =
      SSet.stdSimplex.δ (Fin.last (n + 1)) := by
  rw [simplicialJoinStdIso_inl, CosimplicialObject.δ]
  apply congrArg SSet.stdSimplex.map
  ext j : 3
  change (inl' ⦋n⦌ ⦋0⦌).toOrderHom j = (Fin.last (n + 1)).succAbove j
  rw [inl'_eval, Fin.succAbove_last]
  rfl

/-- Joining a coface with an appended point keeps its index in the first block. -/
theorem suffixPointJoinStdIso_map_delta {n : ℕ} (j : Fin (n + 2)) :
    simplicialJoinBifunctor.map (SSet.stdSimplex.δ j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso (n + 1) 0).hom =
      (simplicialJoinStdIso n 0).hom ≫ SSet.stdSimplex.δ j.castSucc := by
  have hId : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 Δ[0] := SSet.stdSimplex.map_id ⦋0⦌
  rw [← hId]
  simpa only [CosimplicialObject.δ, tensorHomOf_delta_point] using
    simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ j) (𝟙 ⦋0⦌)

private theorem suffixPointJoinHorn_range {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.horn (n + 1) i).ι ×ₘ 𝟙 (Δ[0] : SSet.{u}))) =
      ⨆ j : ({i}ᶜ : Set (Fin (n + 2))),
        SSet.Subcomplex.range (simplicialJoinBifunctor.map (SSet.stdSimplex.δ j.val ×ₘ 𝟙 Δ[0])) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv (Δ[n + 1] : SSet.{u}) Δ[0] d).surjective z
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
    simplicialJoin_map_mem_range_iff, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hp⟩
    obtain ⟨j, hj, hmem⟩ := (terminalAugmentation_horn_mem_range_iff i _ p.1).1 h
    exact ⟨j, hj, hmem, hp⟩
  · rintro ⟨j, hj, hmem, hp⟩
    exact ⟨(terminalAugmentation_horn_mem_range_iff i _ p.1).2 ⟨j, hj, hmem⟩, hp⟩

/-- The joined horn covers the joined images of its included cofaces. -/
theorem suffixPointJoinHorn_image {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.horn (n + 1) i).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso (n + 1) 0).hom) =
      ⨆ j : ({i}ᶜ : Set (Fin (n + 2))), SSet.stdSimplex.face {j.val.castSucc}ᶜ := by
  rw [SSet.Subcomplex.range_comp, suffixPointJoinHorn_range, SSet.Subcomplex.image_iSup]
  simp only [← SSet.Subcomplex.range_comp, suffixPointJoinStdIso_map_delta]
  have hr (j : Fin (n + 2)) :
      SSet.Subcomplex.range ((simplicialJoinStdIso.{u} n 0).hom ≫ SSet.stdSimplex.δ j.castSucc) =
        SSet.stdSimplex.face {j.castSucc}ᶜ := by
    rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top,
      SSet.stdSimplex.range_δ]
  simp only [hr]

/-- After appending a point to a positive-dimensional horn, the image of the
joined horn and its base form the actual horn with the index in the first block. -/
theorem suffixPointJoinHorn_sup_base {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.horn (n + 1) i).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso (n + 1) 0).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinInl Δ[n + 1] Δ[0] ≫ (simplicialJoinStdIso (n + 1) 0).hom) =
      SSet.horn (n + 2) i.castSucc := by
  rw [suffixPointJoinHorn_image, suffixPointJoinStdIso_base, SSet.stdSimplex.range_δ]
  apply le_antisymm
  · refine sup_le (iSup_le fun j ↦ ?_) ?_
    · exact SSet.face_le_horn j.val.castSucc i.castSucc
        (fun h ↦ j.property (Fin.castSucc_injective _ h))
    · exact SSet.face_le_horn (Fin.last (n + 2)) i.castSucc (Fin.castSucc_ne_last i).symm
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    refine Fin.lastCases
      (motive := fun k ↦ k ≠ i.castSucc → SSet.stdSimplex.face.{u} {k}ᶜ ≤ _)
      (fun _ ↦ le_sup_right) ?_ j hj
    intro k hk
    exact le_sup_of_le_left (le_iSup (fun t : ({i}ᶜ : Set (Fin (n + 2))) ↦
      SSet.stdSimplex.face.{u} {t.val.castSucc}ᶜ) ⟨k, fun h ↦ hk (congrArg Fin.castSucc h)⟩)

end LeanFormalizations.Quasicategories
