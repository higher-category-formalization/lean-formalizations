module

import LeanFormalizations.InfinityCosmos.AdjunctionGammaPrism
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Check γ on the nondegenerate triangle of the ordinal two

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open CartesianMonoidalCategory (fst)
open scoped Simplicial

namespace LeanFormalizations.AdjunctionGammaPrismTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories SimplicialSquareGluing

noncomputable section

private abbrev a := (SSet.stdSimplex.isoNerve.{0} 2).hom

theorem free_halves_differ :
    triangle01 ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ Gamma.chosen a ≠
      triangle10 ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ Gamma.chosen a := by
  rw [(Gamma.side02 a).1, (Gamma.side02 a).2]
  intro h
  have e : stdSimplex.σ 0 ≫ stdSimplex.δ 1 = 𝟙 (Δ[2] : SSet.{0}) := by
    rw [← cancel_mono a, Category.assoc, Category.id_comp]
    exact h
  exact (by decide : stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≠ 𝟙 (Δ[2] : SSet.{0})) e

theorem minimum_halves_agree :
    triangle01 ≫ stdSimplex.δ 0 ▷ Δ[1] ≫ Gamma.chosen a =
      triangle10 ≫ stdSimplex.δ 0 ▷ Δ[1] ≫ Gamma.chosen a :=
  (Gamma.side12 a).1.trans (Gamma.side12 a).2.symm

theorem full_space (K : SSet.{0}) :
    (Gamma.space a).KanComplex ∧ HasSimplicialHomotopyInverse (Gamma.projection a) ∧
      ∃! x : K ⟶ Gamma.space a, Gamma.family a x = fst _ K ≫ Gamma.chosen a := by
  refine ⟨Gamma.kan_space a, Gamma.contractible a, Gamma.center a K, Gamma.center_family a K, ?_⟩
  intro y hy
  apply (Gamma.familyEquiv a K).injective
  apply Subtype.ext
  rw [Gamma.familyEquiv_val, Gamma.familyEquiv_val, hy, Gamma.center_family]

universe v u

theorem joint {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
    (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
    {K : SSet.{v}} (x : K ⟶ tetrahedra f g η ε α β) :
    let A := SSet.yonedaEquiv.symm α.simplex
    (stdSimplex.δ 2 ▷ Δ[1]) ▷ K ≫ Normalized.assemble f g η ε α β x =
      (stdSimplex.δ 1 ▷ Δ[1]) ▷ K ≫ Gamma.family A (Gamma.center A K) ≫
        eHomWhiskerLeft SSet Y (f : X ⟶ Y) := by
  intro A
  rw [Gamma.center_family, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  exact Gamma.square f g η ε α β ⟨_, Normalized.assemble_boundary f g η ε α β x⟩

end

end LeanFormalizations.AdjunctionGammaPrismTests
