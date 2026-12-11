module

public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexUnions
public import LeanFormalizations.Quasicategories.SuffixPointJoinHornPushout

/-!
# The boundary of an appended point join

The previous boundary joined with an appended point is the last outer horn.
It glues with the full base along the previous boundary to give the next
boundary. These are the shapes for extension in the point overcategory
and right mapping simplicial set, using the join of Lurie,
*Higher Topos Theory*, Definition 1.2.8.1.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private noncomputable abbrev joinedBoundaryMap (n : ℕ) :
    simplicialJoin (∂Δ[n + 1] : SSet.{u}) Δ[0] ⟶ Δ[n + 2] :=
  simplicialJoinBifunctor.map ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 Δ[0]) ≫
    (simplicialJoinStdIso (n + 1) 0).hom

private theorem joinedBoundaryMap_mono (n : ℕ) : Mono (joinedBoundaryMap.{u} n) := by
  unfold joinedBoundaryMap
  have := simplicialJoin_map_mono (SSet.boundary (n + 1)).ι (𝟙 (Δ[0] : SSet.{u}))
  infer_instance

private theorem range_precomp_iso {A B C : SSet.{u}} (e : A ≅ B) (f : B ⟶ C) :
    SSet.Subcomplex.range (e.hom ≫ f) = SSet.Subcomplex.range f := by
  rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top]

private theorem joinedBoundaryMap_image (n : ℕ) :
    SSet.Subcomplex.range (joinedBoundaryMap.{u} n) =
      ⨆ j : Fin (n + 2), SSet.stdSimplex.face {j.castSucc}ᶜ := by
  unfold joinedBoundaryMap
  rw [SSet.Subcomplex.range_comp, SSet.boundary_eq_iSup, simplicialJoin_range_iSup_left,
    SSet.Subcomplex.image_iSup]
  apply iSup_congr
  intro j
  rw [← SSet.Subcomplex.range_comp]
  let e := simplicialJoinBifunctor.mapIso
    ((SSet.stdSimplex.faceSingletonComplIso.{u} j).prod (Iso.refl (Δ[0] : SSet.{u})))
  rw [← range_precomp_iso e, ← Category.assoc]
  have he : e.hom ≫ simplicialJoinBifunctor.map ((SSet.stdSimplex.face {j}ᶜ).ι ×ₘ 𝟙 Δ[0]) =
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ j ×ₘ 𝟙 Δ[0]) := by
    change simplicialJoinBifunctor.map ((SSet.stdSimplex.faceSingletonComplIso j).hom ×ₘ 𝟙 Δ[0]) ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.face {j}ᶜ).ι ×ₘ 𝟙 Δ[0]) = _
    rw [← Functor.map_comp, prod_comp, Category.id_comp, SSet.stdSimplex.faceSingletonComplIso_hom_ι]
  rw [he, suffixPointJoinStdIso_map_delta, range_precomp_iso, SSet.stdSimplex.range_δ]

private theorem joinedBoundaryMap_range (n : ℕ) :
    SSet.Subcomplex.range (joinedBoundaryMap.{u} n) = SSet.horn (n + 2) (Fin.last (n + 2)) := by
  rw [joinedBoundaryMap_image]
  apply le_antisymm
  · exact iSup_le fun j ↦ SSet.face_le_horn j.castSucc _ (Fin.castSucc_ne_last j)
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    refine Fin.lastCases (motive := fun k ↦ k ≠ Fin.last (n + 2) →
      SSet.stdSimplex.face.{u} {k}ᶜ ≤ ⨆ i : Fin (n + 2), SSet.stdSimplex.face {i.castSucc}ᶜ)
      (fun h ↦ (h rfl).elim)
      (fun i _ ↦ le_iSup (fun k : Fin (n + 2) ↦ SSet.stdSimplex.face.{u} {k.castSucc}ᶜ) i) j hj

/-- A positive-dimensional standard boundary joined with an appended point
is the last outer horn in the join of the corresponding standard simplices. -/
noncomputable def suffixPointJoinBoundaryIso (n : ℕ) :
    simplicialJoin (∂Δ[n + 1] : SSet.{u}) Δ[0] ≅ Λ[n + 2, Fin.last (n + 2)] := by
  have : Mono (joinedBoundaryMap.{u} n) := joinedBoundaryMap_mono n
  exact asIso (SSet.Subcomplex.toRange (joinedBoundaryMap n)) ≪≫
    SSet.Subcomplex.eqToIso (joinedBoundaryMap_range n)

/-- Under the two join comparisons, the boundary-join inclusion is the actual
last outer horn inclusion. -/
@[reassoc]
theorem suffixPointJoinBoundaryIso_hom_ι (n : ℕ) :
    (suffixPointJoinBoundaryIso.{u} n).hom ≫ (SSet.horn (n + 2) (Fin.last (n + 2))).ι =
      simplicialJoinBifunctor.map ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso (n + 1) 0).hom := by
  dsimp [suffixPointJoinBoundaryIso]
  rw [Category.assoc, SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι,
    SSet.Subcomplex.toRange_ι]

private theorem joinedBoundaryMap_sup_base (n : ℕ) :
    SSet.Subcomplex.range (joinedBoundaryMap.{u} n) ⊔
      SSet.Subcomplex.range (SSet.stdSimplex.δ (Fin.last (n + 2))) =
    SSet.boundary (n + 2) := by
  rw [joinedBoundaryMap_image, SSet.stdSimplex.range_δ, SSet.boundary_eq_iSup]
  let face (j : Fin (n + 3)) := SSet.stdSimplex.face.{u} {j}ᶜ
  change (⨆ j : Fin (n + 2), face j.castSucc) ⊔ face (Fin.last (n + 2)) = ⨆ j, face j
  apply le_antisymm
  · exact sup_le (iSup_le fun j ↦ le_iSup face j.castSucc)
      (le_iSup face (Fin.last (n + 2)))
  · apply iSup_le
    intro j
    refine Fin.lastCases (motive := fun k ↦ face k ≤ _) le_sup_right ?_ j
    intro k
    exact le_sup_of_le_left (le_iSup (fun j : Fin (n + 2) ↦ face j.castSucc) k)

private theorem joinedBoundaryMap_inf_base (n : ℕ) :
    SSet.Subcomplex.range (joinedBoundaryMap.{u} n) ⊓
      SSet.Subcomplex.range (SSet.stdSimplex.δ (Fin.last (n + 2))) =
    SSet.Subcomplex.range ((SSet.boundary (n + 1)).ι ≫ SSet.stdSimplex.δ (Fin.last (n + 2))) := by
  have h :
      (SSet.Subcomplex.range (joinedBoundaryMap.{u} n)).preimage
        (SSet.stdSimplex.δ (Fin.last (n + 2))) = SSet.boundary (n + 1) := by
    rw [joinedBoundaryMap_image, SSet.Subcomplex.preimage_iSup, SSet.boundary_eq_iSup]
    apply iSup_congr
    intro j
    simpa only [Fin.succAbove_last] using preimage_face_delta.{u} (Fin.last (n + 2)) j
  rw [← image_preimage_eq_inf_range, h, SSet.Subcomplex.image_eq_range]

/-- The join of the previous boundary with an appended point maps into the next boundary. -/
noncomputable def suffixPointJoinBoundaryToBoundary (n : ℕ) :
    simplicialJoin (∂Δ[n + 1] : SSet.{u}) Δ[0] ⟶ ∂Δ[n + 2] :=
  (SSet.boundary (n + 2)).lift (joinedBoundaryMap n) (joinedBoundaryMap_sup_base n ▸ le_sup_left)

/-- The full base maps into the new boundary by the last coface. -/
def suffixPointJoinBaseToBoundary (n : ℕ) :
    (Δ[n + 1] : SSet.{u}) ⟶ ∂Δ[n + 2] :=
  (SSet.boundary (n + 2)).lift (SSet.stdSimplex.δ (Fin.last (n + 2)))
    (joinedBoundaryMap_sup_base n ▸ le_sup_right)

@[reassoc]
theorem suffixPointJoinBoundaryToBoundary_ι (n : ℕ) :
    suffixPointJoinBoundaryToBoundary.{u} n ≫ (SSet.boundary (n + 2)).ι =
      simplicialJoinBifunctor.map ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso (n + 1) 0).hom :=
  SSet.Subcomplex.lift_ι _ _

@[reassoc]
theorem suffixPointJoinBaseToBoundary_ι (n : ℕ) :
    suffixPointJoinBaseToBoundary.{u} n ≫ (SSet.boundary (n + 2)).ι =
      SSet.stdSimplex.δ (Fin.last (n + 2)) :=
  SSet.Subcomplex.lift_ι _ _

/-- The next boundary is the pushout of the joined boundary and the full base
along the original boundary inclusion. -/
theorem suffixPointJoinBoundary_isPushout (n : ℕ) :
    IsPushout (simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0]) (SSet.boundary (n + 1)).ι
      (suffixPointJoinBoundaryToBoundary n) (suffixPointJoinBaseToBoundary n) := by
  have : Mono (joinedBoundaryMap.{u} n) := joinedBoundaryMap_mono n
  have w : CommSq (simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0]) (SSet.boundary (n + 1)).ι
      (joinedBoundaryMap.{u} n) (SSet.stdSimplex.δ (Fin.last (n + 2))) := by
    refine ⟨?_⟩
    unfold joinedBoundaryMap
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, suffixPointJoinStdIso_base]
  have : Mono (simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ joinedBoundaryMap.{u} n) := by
    rw [w.w]
    infer_instance
  exact SSet.Subcomplex.isPushout_of_range_sup_inf w (joinedBoundaryMap_sup_base n) (by
    rw [w.w]
    exact joinedBoundaryMap_inf_base n)

end LeanFormalizations.Quasicategories
