module

public import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

/-!
# The base intersection of a prefixed point-join horn

Pulling the joined horn back along the coface opposite the prepended point
recovers the original horn. This computes the overlap for the pushout
comparison with the enlarged horn.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Pulling back a coface along a different coface deletes the corresponding original vertex. -/
theorem preimage_face_delta {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (SSet.stdSimplex.face.{u} {i.succAbove j}ᶜ).preimage (SSet.stdSimplex.δ i) =
      SSet.stdSimplex.face {j}ᶜ := by
  ext ⟨⟨d⟩⟩ x
  rw [SSet.Subcomplex.preimage_obj, Set.mem_preimage, SSet.stdSimplex.mem_face_iff,
    SSet.stdSimplex.mem_face_iff]
  have e (k : Fin (d + 1)) :
      ((SSet.stdSimplex.δ i).app (op ⦋d⦌) x) k = i.succAbove (x k) := rfl
  simp only [Finset.mem_compl, Finset.mem_singleton, e, Fin.succAbove_right_inj]

/-- The preimage of the prefixed point-join horn image along its base is the
original horn. -/
theorem prefixPointJoinHorn_preimage_base {n : ℕ} (i : Fin (n + 2)) :
    (SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn (n + 1) i).ι) ≫
          (prefixPointJoinStdIso (n + 1)).hom)).preimage (SSet.stdSimplex.δ (0 : Fin (n + 3))) =
      SSet.horn (n + 1) i := by
  rw [prefixPointJoinHorn_image, SSet.Subcomplex.preimage_iSup, SSet.horn_eq_iSup]
  apply iSup_congr
  intro j
  simpa only [Fin.succAbove_zero] using preimage_face_delta.{u} (0 : Fin (n + 3)) j.val

/-- The image of a preimage is the intersection with the range of the map. -/
theorem image_preimage_eq_inf_range {X Y : SSet.{u}} (B : Y.Subcomplex) (f : X ⟶ Y) :
    (B.preimage f).image f = B ⊓ SSet.Subcomplex.range f := by
  ext d z
  change (∃ x, f.app d x ∈ B.obj d ∧ f.app d x = z) ↔
    z ∈ B.obj d ∧ ∃ x, f.app d x = z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x, rfl⟩
  · rintro ⟨hz, x, rfl⟩
    exact ⟨x, hz, rfl⟩

/-- The overlap of the prefixed point-join horn and its base is the image of
the original horn inside the base. -/
theorem prefixPointJoinHorn_inf_base {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn (n + 1) i).ι) ≫
          (prefixPointJoinStdIso (n + 1)).hom) ⊓
      SSet.Subcomplex.range (SSet.stdSimplex.δ (0 : Fin (n + 3))) =
      SSet.Subcomplex.range ((SSet.horn (n + 1) i).ι ≫ SSet.stdSimplex.δ (0 : Fin (n + 3))) := by
  rw [← image_preimage_eq_inf_range, prefixPointJoinHorn_preimage_base, SSet.Subcomplex.image_eq_range]

-- On the base of the joined inner horn, δ₀ belongs to the overlap and δ₁ does not.
example :
    let B := (SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn 2 (1 : Fin 3)).ι) ≫
        (prefixPointJoinStdIso 2).hom)).preimage (SSet.stdSimplex.δ (0 : Fin 4))
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)) ∈ B.obj (op ⦋1⦌) ∧
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 3)) ∉ B.obj (op ⦋1⦌) := by
  dsimp only
  rw [prefixPointJoinHorn_preimage_base, SSet.objEquiv_symm_δ_mem_horn_iff,
    SSet.objEquiv_symm_δ_notMem_horn_iff]
  decide

end LeanFormalizations.Quasicategories
