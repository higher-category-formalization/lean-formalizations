module

public import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection
public import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# The pushout presenting a prefixed point-join horn

A point joined with a horn and the full base glue along the original horn
to give the shifted horn. This is the point case of the join comparison
used in the proof of HTT Lemma 2.1.2.3.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private noncomputable abbrev joinedHornMap {n : ℕ} (i : Fin (n + 2)) :
    simplicialJoin (Δ[0] : SSet.{u}) (Λ[n + 1, i] : SSet.{u}) ⟶ Δ[n + 2] :=
  simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (SSet.horn (n + 1) i).ι) ≫
    (prefixPointJoinStdIso (n + 1)).hom

private theorem joinedHornMap_sup_base {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range (joinedHornMap.{u} i) ⊔
      SSet.Subcomplex.range (SSet.stdSimplex.δ (0 : Fin (n + 3))) =
        SSet.horn (n + 2) i.succ := by
  simpa only [prefixPointJoinStdIso_base] using (prefixPointJoinHorn_sup_base.{u} i)

/-- The point-joined horn maps into the shifted horn through its actual join comparison. -/
noncomputable def prefixPointJoinHornToHorn {n : ℕ} (i : Fin (n + 2)) :
    simplicialJoin (Δ[0] : SSet.{u}) (Λ[n + 1, i] : SSet.{u}) ⟶ Λ[n + 2, i.succ] :=
  (SSet.horn (n + 2) i.succ).lift (joinedHornMap i) (joinedHornMap_sup_base i ▸ le_sup_left)

/-- The full base maps into the shifted horn as the face opposite the point. -/
def prefixPointJoinBaseToHorn {n : ℕ} (i : Fin (n + 2)) :
    (Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 2, i.succ] :=
  (SSet.horn (n + 2) i.succ).lift (SSet.stdSimplex.δ (0 : Fin (n + 3)))
    (joinedHornMap_sup_base i ▸ le_sup_right)

@[reassoc]
theorem prefixPointJoinHornToHorn_ι {n : ℕ} (i : Fin (n + 2)) :
    prefixPointJoinHornToHorn.{u} i ≫ (SSet.horn (n + 2) i.succ).ι =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (SSet.horn (n + 1) i).ι) ≫
        (prefixPointJoinStdIso (n + 1)).hom :=
  SSet.Subcomplex.lift_ι _ _

@[reassoc]
theorem prefixPointJoinBaseToHorn_ι {n : ℕ} (i : Fin (n + 2)) :
    prefixPointJoinBaseToHorn.{u} i ≫ (SSet.horn (n + 2) i.succ).ι =
      SSet.stdSimplex.δ (0 : Fin (n + 3)) :=
  SSet.Subcomplex.lift_ι _ _

/-- The shifted horn is the pushout of a prefixed point-join horn and the full
base along the original horn inclusion. -/
theorem prefixPointJoinHorn_isPushout {n : ℕ} (i : Fin (n + 2)) :
    IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) Λ[n + 1, i]) (SSet.horn (n + 1) i).ι
      (prefixPointJoinHornToHorn i) (prefixPointJoinBaseToHorn i) := by
  let f := simplicialJoinInr (Δ[0] : SSet.{u}) Λ[n + 1, i]
  let g := (SSet.horn (n + 1) i).ι
  let a := joinedHornMap.{u} i
  let b := SSet.stdSimplex.{u}.δ (0 : Fin (n + 3))
  have w : CommSq f g a b := by
    constructor
    change f ≫ (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ g) ≫ (prefixPointJoinStdIso (n + 1)).hom) =
      g ≫ b
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      prefixPointJoinStdIso_base]
  have : Mono a := by
    have := simplicialJoin_map_mono (𝟙 (Δ[0] : SSet.{u})) g
    change Mono (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ g) ≫ (prefixPointJoinStdIso (n + 1)).hom)
    infer_instance
  have : Mono b := by
    change Mono (SSet.stdSimplex.δ (0 : Fin (n + 3)))
    apply (NatTrans.mono_iff_mono_app _).2
    intro d
    apply (mono_iff_injective _).2
    intro x y h
    apply SSet.stdSimplex.objEquiv.injective
    apply (cancel_mono (SimplexCategory.δ (0 : Fin (n + 3)))).1
    exact congrArg SSet.stdSimplex.objEquiv h
  have : Mono (f ≫ a) := by
    rw [w.w]
    infer_instance
  exact SSet.Subcomplex.isPushout_of_range_sup_inf w (joinedHornMap_sup_base i) (by
    rw [w.w]
    exact prefixPointJoinHorn_inf_base.{u} i)

private noncomputable abbrev prefixJoinedBoundaryMap (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ⟶ Δ[n + 1] :=
  simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (SSet.boundary n).ι) ≫ (prefixPointJoinStdIso n).hom

private theorem prefixJoinedBoundaryMap_range (n : ℕ) :
    SSet.Subcomplex.range (prefixJoinedBoundaryMap.{u} n) = SSet.horn (n + 1) 0 := by
  change SSet.Subcomplex.range
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.boundary n).ι) ≫
      (prefixPointJoinStdIso n).hom) = _
  rw [← prefixPointJoinBoundaryIso_hom_ι, SSet.Subcomplex.range_comp,
    SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top]
  exact Subfunctor.range_ι _

private theorem prefixJoinedBoundaryMap_sup_base (n : ℕ) :
    SSet.Subcomplex.range (prefixJoinedBoundaryMap.{u} n) ⊔
      SSet.Subcomplex.range (SSet.stdSimplex.δ (0 : Fin (n + 2))) =
    SSet.boundary (n + 1) := by
  rw [prefixJoinedBoundaryMap_range, SSet.stdSimplex.range_δ, SSet.horn_eq_iSup, SSet.boundary_eq_iSup]
  let face (i : Fin (n + 2)) := SSet.stdSimplex.face.{u} {i}ᶜ
  change (⨆ i : ({0}ᶜ : Set (Fin (n + 2))), face i.val) ⊔ face 0 = ⨆ i, face i
  apply le_antisymm
  · exact sup_le (iSup_le fun i => le_iSup face i.val) (le_iSup face 0)
  · apply iSup_le
    intro i
    by_cases hi : i = 0
    · subst i
      exact le_sup_right
    · exact le_sup_of_le_left (le_iSup (fun i : ({0}ᶜ : Set (Fin (n + 2))) => face i.val) ⟨i, hi⟩)

private theorem prefixJoinedBoundaryMap_inf_base (n : ℕ) :
    SSet.Subcomplex.range (prefixJoinedBoundaryMap.{u} n) ⊓
      SSet.Subcomplex.range (SSet.stdSimplex.δ (0 : Fin (n + 2))) =
    SSet.Subcomplex.range ((SSet.boundary n).ι ≫ SSet.stdSimplex.δ (0 : Fin (n + 2))) := by
  have h : (SSet.Subcomplex.range (prefixJoinedBoundaryMap.{u} n)).preimage
      (SSet.stdSimplex.δ (0 : Fin (n + 2))) = SSet.boundary n := by
    rw [prefixJoinedBoundaryMap_range, SSet.horn_eq_iSup, SSet.Subcomplex.preimage_iSup, SSet.boundary_eq_iSup]
    let face (i : Fin (n + 2)) := (SSet.stdSimplex.face.{u} {i}ᶜ).preimage
      (SSet.stdSimplex.δ (0 : Fin (n + 2)))
    let boundary := ⨆ k : Fin (n + 1), SSet.stdSimplex.face.{u} {k}ᶜ
    change (⨆ i : ({0}ᶜ : Set (Fin (n + 2))), face i.val) = boundary
    have hface (k : Fin (n + 1)) : face k.succ = SSet.stdSimplex.face.{u} {k}ᶜ := by
      simpa only [face, Fin.succAbove_zero] using preimage_face_delta.{u} (0 : Fin (n + 2)) k
    apply le_antisymm
    · apply iSup_le
      rintro ⟨i, hi⟩
      refine Fin.cases (motive := fun i => i ≠ 0 → face i ≤ boundary) (fun h => (h rfl).elim) ?_ i hi
      intro k _
      rw [hface]
      exact le_iSup (fun l : Fin (n + 1) => SSet.stdSimplex.face.{u} {l}ᶜ) k
    · apply iSup_le
      intro k
      rw [← hface]
      exact le_iSup (fun j : ({0}ᶜ : Set (Fin (n + 2))) => face j.val) ⟨k.succ, Fin.succ_ne_zero k⟩
  rw [← image_preimage_eq_inf_range, h, SSet.Subcomplex.image_eq_range]

/-- The join of a point and the preceding boundary includes into the next boundary. -/
noncomputable def prefixPointJoinBoundaryToBoundary (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ⟶ ∂Δ[n + 1] :=
  (SSet.boundary (n + 1)).lift (prefixJoinedBoundaryMap n) (prefixJoinedBoundaryMap_sup_base n ▸ le_sup_left)

@[reassoc]
theorem prefixPointJoinBoundaryToBoundary_ι (n : ℕ) :
    prefixPointJoinBoundaryToBoundary.{u} n ≫ (SSet.boundary (n + 1)).ι =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (SSet.boundary n).ι) ≫ (prefixPointJoinStdIso n).hom :=
  SSet.Subcomplex.lift_ι _ _

/-- The new boundary is the union of the joined boundary and the full base
along the preceding boundary, including in degree zero. -/
theorem prefixPointJoinBoundary_isPushout (n : ℕ) :
    IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u})) (SSet.boundary n).ι
      (prefixPointJoinBoundaryToBoundary n) (SSet.boundary.ι (0 : Fin (n + 2))) := by
  let a := prefixJoinedBoundaryMap.{u} n
  let b := SSet.stdSimplex.{u}.δ (0 : Fin (n + 2))
  have w : CommSq (simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u})) (SSet.boundary n).ι a b := by
    constructor
    dsimp only [a, b]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, prefixPointJoinStdIso_base]
  have : Mono a := by
    have := simplicialJoin_map_mono (𝟙 (Δ[0] : SSet.{u})) (SSet.boundary n).ι
    dsimp only [a]
    infer_instance
  have : Mono b := inferInstanceAs (Mono (SSet.stdSimplex.δ (0 : Fin (n + 2))))
  have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[n] : SSet.{u}) ≫ a) := by
    rw [w.w]
    infer_instance
  exact SSet.Subcomplex.isPushout_of_range_sup_inf w (prefixJoinedBoundaryMap_sup_base n) (by
    rw [w.w]
    exact prefixJoinedBoundaryMap_inf_base n)

-- At the lowest-dimensional left horn, the three vertices form Λ[2,1]
-- with the two given edges completing the pushout span.
example :
    IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) Λ[1, (0 : Fin 2)]) (SSet.horn 1 (0 : Fin 2)).ι
      (prefixPointJoinHornToHorn (0 : Fin 2)) (prefixPointJoinBaseToHorn (0 : Fin 2)) ∧
    prefixPointJoinBaseToHorn (0 : Fin 2) ≫ (SSet.horn 2 (1 : Fin 3)).ι =
      SSet.stdSimplex.δ (0 : Fin 3) ∧
    prefixPointJoinHornToHorn (0 : Fin 2) ≫ (SSet.horn 2 (1 : Fin 3)).ι =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (SSet.horn 1 (0 : Fin 2)).ι) ≫
        (prefixPointJoinStdIso 1).hom :=
  ⟨prefixPointJoinHorn_isPushout (0 : Fin 2), prefixPointJoinBaseToHorn_ι (0 : Fin 2),
    prefixPointJoinHornToHorn_ι (0 : Fin 2)⟩

end LeanFormalizations.Quasicategories
