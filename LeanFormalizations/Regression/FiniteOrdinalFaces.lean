module

import LeanFormalizations.Quasicategories.FiniteOrdinalFaces
import Mathlib.Tactic.FinCases

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.FiniteOrdinalFacesTests

open FiniteOrdinalFaces

-- A supplied enumeration acts on literal vertices and their inverse.
example {E : Type u} [LinearOrder E] {n d : ℕ} (e : E ≃o Fin (n + 1))
    (x : (Δ[n] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    ((ordinalNerveIso e).hom.app _ x).obj i = e.symm (x i) :=
  ordinalNerveIso_hom_app_obj e x i

example {E : Type u} [LinearOrder E] {n d : ℕ} (e : E ≃o Fin (n + 1))
    (x : (nerve E) _⦋d⦌) (i : Fin (d + 1)) :
    ((ordinalNerveIso e).inv.app _ x) i = e (x.obj i) :=
  ordinalNerveIso_inv_app_apply e x i

example (E : Type u) [LinearOrder E] [Finite E] [Nonempty E] :
    ∃ n : ℕ, Nonempty ((Δ[n] : SSet.{u}) ≅ nerve E) :=
  finiteOrdinalNerve_exists E

private def topTwo : (Δ[2] : SSet.{u}) _⦋2⦌ :=
  stdSimplex.objEquiv.symm (𝟙 _)

example :
    (((ordinalNerveIso (ULift.orderIso : ULift.{u} (Fin 3) ≃o Fin 3)).hom.app _
      topTwo.{u}).obj (2 : Fin 3)).down = 2 := by
  simp only [ordinalNerveIso_hom_app_obj]
  rfl

example {E F : Type u} [LinearOrder E] [LinearOrder F] (f : E ↪o F) :
    Mono (ordinalInclusion f) := ordinalInclusion_mono f

-- An actual nonconsecutive subset of the 2-simplex, with two distinct
-- objects and a nonidentity arrow in its ordinary nerve.
private abbrev s02 : Finset (Fin 3) := {0, 2}
private abbrev lo : ULift.{u} (↥s02) := ⟨⟨0, by decide⟩⟩
private abbrev hi : ULift.{u} (↥s02) := ⟨⟨2, by decide⟩⟩
private def subsetEdge : (nerve (ULift.{u} (↥s02))) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (by decide : lo.{u} ≤ hi.{u}))

example :
    ((faceNerveInclusion.{u} s02).app _ subsetEdge.{u}) (0 : Fin 2) = 0 ∧
    ((faceNerveInclusion.{u} s02).app _ subsetEdge.{u}) (1 : Fin 2) = 2 := by
  constructor
  · simp only [faceNerveInclusion_app_apply]
    rfl
  · simp only [faceNerveInclusion_app_apply]
    rfl

example : Mono (faceNerveInclusion.{u} s02) := faceNerveInclusion_mono s02

example :
    (faceNerveIso.{u} s02).hom ≫ (stdSimplex.face.{u} s02).ι =
      faceNerveInclusion.{u} s02 := faceNerveIso_hom_ι s02

example : Subcomplex.range (faceNerveInclusion.{u} (∅ : Finset (Fin 3))) = ⊥ := by
  rw [range_faceNerveInclusion, stdSimplex.face_empty]

private def edge02 : (Δ[2] : SSet.{u}) _⦋1⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide))

-- The moving long edge belongs to the actual nerve range of its subset,
-- but not to a different subset missing its target.
example : edge02.{u} ∈ (Subcomplex.range (faceNerveInclusion.{u} s02)).obj (op ⦋1⦌) := by
  rw [range_faceNerveInclusion, stdSimplex.mem_face_iff]
  intro i
  fin_cases i <;> decide

example : edge02.{u} ∉
    (Subcomplex.range (faceNerveInclusion.{u} ({0, 1} : Finset (Fin 3)))).obj (op ⦋1⦌) := by
  rw [range_faceNerveInclusion, stdSimplex.mem_face_iff]
  intro h
  have h₂ := h (1 : Fin 2)
  change (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) at h₂
  exact (by decide : ¬ (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) h₂

-- Zero-dimensional boundary, including the empty face.
example :
    (⨆ S : {S : Finset (Fin 1) // S ≠ Finset.univ},
        Subcomplex.range (faceNerveInclusion.{u} S.1)) = ⊥ := by
  rw [← boundary_eq_iSup_nerveFaces, boundary_zero]

example : topTwo.{u} ∉ (boundary.{u} 2).obj (op ⦋2⦌) := by
  rw [boundary_eq_iSup_nerveFaces, Subfunctor.iSup_obj, Set.mem_iUnion]
  rintro ⟨S, h⟩
  rw [range_faceNerveInclusion, stdSimplex.mem_face_iff] at h
  apply S.property
  rw [Finset.eq_univ_iff_forall]
  intro j
  have hj := h j
  change j ∈ S.1 at hj
  exact hj

-- The inner and outer horns in dimension two differ on the actual long edge.
example : edge02.{u} ∉ (horn.{u} 2 (1 : Fin 3)).obj (op ⦋1⦌) := by
  rw [horn_eq_iSup_nerveFaces 1 1, Subfunctor.iSup_obj, Set.mem_iUnion]
  rintro ⟨S, h⟩
  rw [range_faceNerveInclusion, stdSimplex.mem_face_iff] at h
  have h₀ := h (0 : Fin 2)
  have h₂ := h (1 : Fin 2)
  change (0 : Fin 3) ∈ S.1 at h₀
  change (2 : Fin 3) ∈ S.1 at h₂
  apply S.property.1
  rw [Finset.eq_univ_iff_forall]
  intro j
  fin_cases j
  · exact h₀
  · exact S.property.2
  · exact h₂

example : edge02.{u} ∈ (horn.{u} 2 (0 : Fin 3)).obj (op ⦋1⦌) := by
  rw [horn_eq_iSup_nerveFaces 1 0, Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨⟨s02, by decide, by decide⟩, ?_⟩
  rw [range_faceNerveInclusion, stdSimplex.mem_face_iff]
  intro i
  fin_cases i <;> decide

private def edge02Three : (Δ[3] : SSet.{u}) _⦋1⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin 4) 2 (by decide))

-- Higher-dimensional moving separation: the same nonconsecutive edge
-- is in a horn but cannot be in the geometric spine.
example : edge02Three.{u} ∈ (horn.{u} 3 (1 : Fin 4)).obj (op ⦋1⦌) := by
  rw [horn_eq_iSup_nerveFaces 2 1, Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨⟨{0, 1, 2}, by decide, by decide⟩, ?_⟩
  rw [range_faceNerveInclusion, stdSimplex.mem_face_iff]
  intro i
  fin_cases i <;> decide

example : edge02Three.{u} ∉ (SimplexCoordinate.spineSubcomplex.{u} 3).obj (op ⦋1⦌) := by
  rw [spine_eq_iSup_nerveFaces 2, Subfunctor.iSup_obj, Set.mem_iUnion]
  rintro ⟨j, h⟩
  rw [range_faceNerveInclusion, stdSimplex.mem_face_iff] at h
  have h₀ := h (0 : Fin 2)
  have h₂ := h (1 : Fin 2)
  change (0 : Fin 4) ∈ ({j.castSucc, j.succ} : Finset (Fin 4)) at h₀
  change (2 : Fin 4) ∈ ({j.castSucc, j.succ} : Finset (Fin 4)) at h₂
  have impossible : ∀ j : Fin 3, ¬ ((0 : Fin 4) ∈
      ({j.castSucc, j.succ} : Finset (Fin 4)) ∧
        (2 : Fin 4) ∈ ({j.castSucc, j.succ} : Finset (Fin 4))) := by decide
  exact impossible j ⟨h₀, h₂⟩

-- The source's final parenthetical: the inner two-horn is precisely
-- the geometric two-spine. The three-dimensional test above shows
-- this accidental low-dimensional equality is not asserted generally.
example : horn.{u} 2 (1 : Fin 3) = SimplexCoordinate.spineSubcomplex.{u} 2 := by
  rw [horn_eq_iSup, SimplexCoordinate.spine_succ_eq 1]
  apply le_antisymm
  · apply iSup_le
    intro j
    have hji : j.1 ≠ 1 := j.property
    have hcases : ∀ j : Fin 3, j ≠ 1 → j = 0 ∨ j = 2 := by decide
    rcases hcases j.1 hji with h | h
    · have heq : ({j.1}ᶜ : Finset (Fin 3)) =
          ({(1 : Fin 2).castSucc, (1 : Fin 2).succ} : Finset (Fin 3)) := by
        exact (congrArg (fun a : Fin 3 => ({a}ᶜ : Finset (Fin 3))) h).trans (by decide)
      rw [heq]
      exact le_iSup (fun i : Fin 2 => stdSimplex.face.{u} {i.castSucc, i.succ}) 1
    · have heq : ({j.1}ᶜ : Finset (Fin 3)) =
          ({(0 : Fin 2).castSucc, (0 : Fin 2).succ} : Finset (Fin 3)) := by
        exact (congrArg (fun a : Fin 3 => ({a}ᶜ : Finset (Fin 3))) h).trans (by decide)
      rw [heq]
      exact le_iSup (fun i : Fin 2 => stdSimplex.face.{u} {i.castSucc, i.succ}) 0
  · apply iSup_le
    intro i
    have hcases : ∀ i : Fin 2, ∃ j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)),
        ({i.castSucc, i.succ} : Finset (Fin 3)) = {j.1}ᶜ := by
      intro i
      fin_cases i
      · exact ⟨⟨2, by change (2 : Fin 3) ≠ 1; decide⟩, by decide⟩
      · exact ⟨⟨0, by change (0 : Fin 3) ≠ 1; decide⟩, by decide⟩
    obtain ⟨j, hj⟩ := hcases i
    rw [hj]
    exact le_iSup (fun j : ({(1 : Fin 3)}ᶜ : Set (Fin 3)) =>
      stdSimplex.face.{u} {j.1}ᶜ) j

-- Rigidity applies to any actual automorphism, not just a chosen comparison.
example (e : (Δ[3] : SSet.{u}) ≅ Δ[3]) : e = Iso.refl _ :=
  standardSimplex_automorphism_eq_refl 3 e

example (E : Type u) [LinearOrder E] [Finite E] [Nonempty E]
    (e : nerve E ≅ nerve E) : e = Iso.refl _ :=
  finiteOrdinalNerve_automorphism_eq_refl E e

end LeanFormalizations.Quasicategories.FiniteOrdinalFacesTests
