module

import RiehlVerity.Quasicategories.CommaHomotopyComparison
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Direction and strict lifting tests for Elements 3.1.7

The walking arrow distinguishes the two orders of the endpoints. A
nonidentity square in the ordinary comma category must lift with both
of its sides, and its lift cannot be an isomorphism.
-/

open CategoryTheory SSet MonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.CommaHomotopyComparisonTests

open Quasicategories Quasicategories.CommaHomotopyComparison

noncomputable section

private abbrev I := nerve (Fin 2)
private abbrev x : I _⦋0⦌ := nerveEquiv.symm 0
private abbrev y : I _⦋0⦌ := nerveEquiv.symm 1
private abbrev l : I ⟶ I := SSet.const x
private abbrev r : I ⟶ I := SSet.const y
private def u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y :=
  HomotopyCategory.homMk (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

private theorem no_reverse (m : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x) : False := by
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom m
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv e))

private theorem forward :
    ∃ z, (comparison l r).obj z = ⟨HomotopyCategory.mk y, HomotopyCategory.mk x, u⟩ :=
  (comparison_isSmothering l r).surjective _

private theorem backward : IsEmpty (comma r l).HomotopyCategory :=
  ⟨fun z ↦ no_reverse ((comparison r l).obj z).hom⟩

private abbrev F := mapHomotopyCategory (𝟙 I)
private def a : Comma F F := ⟨HomotopyCategory.mk x, HomotopyCategory.mk y, u⟩
private def b : Comma F F := ⟨HomotopyCategory.mk y, HomotopyCategory.mk y, 𝟙 _⟩

private def square : a ⟶ b where
  left := u
  right := 𝟙 _
  w := by
    change F.map u ≫ 𝟙 _ = u ≫ F.map (𝟙 (HomotopyCategory.mk y))
    erw [F.map_id, Category.comp_id]

private theorem lift_square :
    let T := comparison (𝟙 I) (𝟙 I)
    ∃ (v w : (comma (𝟙 I) (𝟙 I)).HomotopyCategory) (z : v ⟶ w),
      Arrow.mk (T.map z) = Arrow.mk square ∧ ¬ IsIso z := by
  let T := comparison (𝟙 I) (𝟙 I)
  have h := comparison_isSmothering (𝟙 I) (𝟙 I)
  obtain ⟨v, hv⟩ := h.surjective a
  obtain ⟨w, hw⟩ := h.surjective b
  let := h.full
  obtain ⟨z, hz⟩ := T.map_surjective (eqToHom hv ≫ square ≫ eqToHom hw.symm)
  refine ⟨v, w, z, ?_, ?_⟩
  · change Arrow.mk (T.map z) = _
    rw [hz, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  · intro i
    exact no_reverse (eqToHom hw.symm ≫ T.map (inv z) ≫ eqToHom hv).left

end

end LeanFormalizations.CommaHomotopyComparisonTests
