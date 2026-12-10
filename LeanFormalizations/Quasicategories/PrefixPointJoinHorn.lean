module

public import LeanFormalizations.Quasicategories.PointJoinFaceIndices
public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The horn obtained by prepending a point

The image of the join with a horn, together with its base, is the horn
whose omitted vertex index rises by one. This is the subcomplex calculation
used with the join of HTT Definition 1.2.8.1 and its slice projections.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

/-- In each augmented degree, the image of a positive-dimensional horn is the union
of the images of its included cofaces. -/
theorem terminalAugmentation_horn_mem_range_iff {n : ℕ} (i : Fin (n + 2))
    (K : AugmentedSimplexCategoryᵒᵖ)
    (z : (terminalAugmentation.{u}.obj (Δ[n + 1] : SSet.{u})).obj K) :
    z ∈ Set.range ((terminalAugmentation.map (SSet.horn (n + 1) i).ι).app K) ↔
      ∃ j : Fin (n + 2), j ≠ i ∧
        z ∈ Set.range ((terminalAugmentation.map (SSet.stdSimplex.δ j)).app K) := by
  rcases K with ⟨K⟩
  cases K with
  | star =>
    constructor
    · intro _
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj, PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
    · intro _
      exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
  | of K =>
    let z' : (Δ[n + 1] : SSet.{u}).obj (op K) := z
    change z' ∈ (SSet.Subcomplex.range (SSet.horn (n + 1) i).ι).obj (op K) ↔
      ∃ j : Fin (n + 2), j ≠ i ∧ z' ∈ (SSet.Subcomplex.range (SSet.stdSimplex.δ j)).obj (op K)
    simp only [Subfunctor.range_ι, SSet.horn_eq_iSup, SSet.stdSimplex.range_δ, Subfunctor.iSup_obj,
      Set.mem_iUnion, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff, exists_prop]

private theorem prefixPointJoinHorn_range {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn (n + 1) i).ι)) =
      ⨆ j : ({i}ᶜ : Set (Fin (n + 2))),
        SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.stdSimplex.δ j.val)) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv (Δ[0] : SSet.{u}) Δ[n + 1] d).surjective z
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
    simplicialJoin_map_mem_range_iff, Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, h⟩
    obtain ⟨j, hj, hmem⟩ := (terminalAugmentation_horn_mem_range_iff i _ p.2).1 h
    exact ⟨j, hj, hp, hmem⟩
  · rintro ⟨j, hj, hp, hmem⟩
    exact ⟨hp, (terminalAugmentation_horn_mem_range_iff i _ p.2).2 ⟨j, hj, hmem⟩⟩

/-- The join with a point prepended is the standard simplex one degree larger. -/
noncomputable def prefixPointJoinStdIso (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ≅ Δ[n + 1] :=
  simplicialJoinStdIso 0 n ≪≫ SSet.stdSimplex.mapIso (prefixPointOrdinalIso n)

/-- Under the standard comparison the base inclusion is the face opposite the point. -/
theorem prefixPointJoinStdIso_base (n : ℕ) :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫ (prefixPointJoinStdIso n).hom =
      SSet.stdSimplex.δ (0 : Fin (n + 2)) := by
  simp only [prefixPointJoinStdIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    simplicialJoinStdIso_inr, ← Functor.map_comp, CosimplicialObject.δ]
  apply congrArg SSet.stdSimplex.map
  ext j : 3
  change (prefixPointOrdinalIso n).hom.toOrderHom ((inr' ⦋0⦌ ⦋n⦌).toOrderHom j) =
    (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom j
  apply Fin.ext
  rw [prefixPointOrdinalIso_value, inr'_eval]
  simp [SimplexCategory.δ, Nat.add_comm]

private theorem prefixPointJoinStdIso_map_delta {n : ℕ} (j : Fin (n + 2)) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ j) ≫
        (prefixPointJoinStdIso (n + 1)).hom =
      (prefixPointJoinStdIso n).hom ≫ SSet.stdSimplex.δ j.succ := by
  have h :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ j) ≫
          (simplicialJoinStdIso 0 (n + 1)).hom =
        (simplicialJoinStdIso 0 n).hom ≫ SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ j)) := by
    have hId : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 Δ[0] :=
      SSet.stdSimplex.map_id ⦋0⦌
    rw [← hId]
    exact simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ j)
  simp only [prefixPointJoinStdIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, h]
  simp only [Category.assoc, ← Functor.map_comp, CosimplicialObject.δ, tensorHomOf_point_delta]

private theorem shiftedFaces_sup_base {n : ℕ} (i : Fin (n + 2)) :
    (⨆ j : ({i}ᶜ : Set (Fin (n + 2))), SSet.stdSimplex.face.{u} {j.val.succ}ᶜ) ⊔
      SSet.stdSimplex.face { (0 : Fin (n + 3)) }ᶜ = SSet.horn (n + 2) i.succ := by
  apply le_antisymm
  · refine sup_le (iSup_le fun j ↦ ?_) ?_
    · exact SSet.face_le_horn j.val.succ i.succ
        (fun h ↦ j.property (Fin.succ_injective _ h))
    · exact SSet.face_le_horn 0 i.succ (Fin.succ_ne_zero _).symm
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    refine Fin.cases (motive := fun k ↦ k ≠ i.succ → SSet.stdSimplex.face.{u} {k}ᶜ ≤ _)
      (fun _ ↦ le_sup_right) ?_ j hj
    intro k hk
    exact le_sup_of_le_left (le_iSup (fun t : ({i}ᶜ : Set (Fin (n + 2))) ↦
      SSet.stdSimplex.face.{u} {t.val.succ}ᶜ) ⟨k, fun he ↦ hk (congrArg Fin.succ he)⟩)

/-- The comparison takes the image of a point-joined horn to the union of
the faces at the shifted indices of the original horn. -/
theorem prefixPointJoinHorn_image {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn (n + 1) i).ι) ≫
          (prefixPointJoinStdIso (n + 1)).hom) =
      ⨆ j : ({i}ᶜ : Set (Fin (n + 2))), SSet.stdSimplex.face {j.val.succ}ᶜ := by
  rw [SSet.Subcomplex.range_comp, prefixPointJoinHorn_range, SSet.Subcomplex.image_iSup]
  simp only [← SSet.Subcomplex.range_comp, prefixPointJoinStdIso_map_delta]
  have hr (j : Fin (n + 2)) :
      SSet.Subcomplex.range ((prefixPointJoinStdIso.{u} n).hom ≫ SSet.stdSimplex.δ j.succ) =
        SSet.stdSimplex.face {j.succ}ᶜ := by
    rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top,
      SSet.stdSimplex.range_δ]
  simp only [hr]

/-- After prepending a point to a positive-dimensional horn, the image of the
joined horn together with the base is the actual horn with shifted index. -/
theorem prefixPointJoinHorn_sup_base {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn (n + 1) i).ι) ≫
          (prefixPointJoinStdIso (n + 1)).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinInr Δ[0] Δ[n + 1] ≫ (prefixPointJoinStdIso (n + 1)).hom) =
      SSet.horn (n + 2) i.succ := by
  rw [prefixPointJoinHorn_image, prefixPointJoinStdIso_base, SSet.stdSimplex.range_δ]
  exact shiftedFaces_sup_base i

-- The prepended vertex belongs to the hull of the inner horn at index 1.
example : SSet.stdSimplex.const 3 0 (op ⦋0⦌) ∈
    (SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn 2 (1 : Fin 3)).ι) ≫
          (prefixPointJoinStdIso 2).hom) ⊔
      SSet.Subcomplex.range (simplicialJoinInr Δ[0] Δ[2] ≫ (prefixPointJoinStdIso 2).hom)).obj
        (op ⦋0⦌) := by
  rw [prefixPointJoinHorn_sup_base, SSet.mem_horn_iff_notMem_range]
  refine ⟨1, by decide, ?_⟩
  rintro ⟨j, hj⟩
  change (0 : Fin 4) = 1 at hj
  exact (by decide : (0 : Fin 4) ≠ 1) hj

-- At the last endpoint the shifted horn excludes the last coface, and includes the base.
example :
    let H := SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn 2 (2 : Fin 3)).ι) ≫
          (prefixPointJoinStdIso 2).hom) ⊔
      SSet.Subcomplex.range (simplicialJoinInr Δ[0] Δ[2] ≫ (prefixPointJoinStdIso 2).hom)
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (3 : Fin 4)) ∉ H.obj (op ⦋2⦌) ∧
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 4)) ∈ H.obj (op ⦋2⦌) := by
  dsimp only
  rw [prefixPointJoinHorn_sup_base, SSet.objEquiv_symm_δ_notMem_horn_iff,
    SSet.objEquiv_symm_δ_mem_horn_iff]
  decide

end LeanFormalizations.Quasicategories
