module

import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-! Ordinary-import checks for the actual replacement of the walking arrow and a Kan fibration
with non-Kan base. -/

open CategoryTheory Opposite MorphismProperty HomotopicalAlgebra SSet
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev I : SSet.{0} := Δ[1]

private theorem walkingArrow_not_kan : ¬ I.KanComplex := by
  intro h
  let : I.KanComplex := h
  let e := Edge.mk' (SSet.yonedaEquiv (𝟙 I))
  obtain ⟨inverse⟩ := edge_mem_equivalenceCore_iff.mp
    (range_le_equivalenceCore_of_kanComplex (𝟙 I) (op ⦋1⦌) ⟨e.edge, rfl⟩)
  let back : I ⟶ I := SSet.yonedaEquiv.symm inverse.inv.edge
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ back = stdSimplex.δ (0 : Fin 2) := by
    change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm inverse.inv.edge = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq]
    change SSet.yonedaEquiv.symm (I.δ (0 : Fin 2) (SSet.yonedaEquiv (𝟙 I))) = _
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ back = stdSimplex.δ (1 : Fin 2) := by
    change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm inverse.inv.edge = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq]
    change SSet.yonedaEquiv.symm (I.δ (1 : Fin 2) (SSet.yonedaEquiv (𝟙 I))) = _
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id]
  let g := stdSimplex.preimage back
  have hg : stdSimplex.map g = back := stdSimplex.map_preimage back
  have g₀ : SimplexCategory.δ (1 : Fin 2) ≫ g = SimplexCategory.δ (0 : Fin 2) :=
    stdSimplex.{0}.map_injective (by rw [Functor.map_comp, hg]; exact h₀)
  have g₁ : SimplexCategory.δ (0 : Fin 2) ≫ g = SimplexCategory.δ (1 : Fin 2) :=
    stdSimplex.{0}.map_injective (by rw [Functor.map_comp, hg]; exact h₁)
  have zero : g.toOrderHom 0 = 1 := congrArg (fun i : ⦋0⦌ ⟶ ⦋1⦌ ↦ i.toOrderHom 0) g₀
  have one : g.toOrderHom 1 = 0 := congrArg (fun i : ⦋0⦌ ⟶ ⦋1⦌ ↦ i.toOrderHom 0) g₁
  have hmono := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [zero, one] at hmono
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hmono

example : ¬ I.KanComplex ∧ (exInfinity.obj I).KanComplex ∧
    anodyneExtensions (exInfinityUnit.app I) :=
  ⟨walkingArrow_not_kan, kanComplex_exInfinity I, anodyneExtensions_exInfinityUnit I⟩

private def projection : I ⊗ coherentIso.{0} ⟶ I := fst _ _

example : ¬ I.KanComplex ∧ Fibration (exInfinity.map projection) ∧
    (monomorphisms SSet.{0}).rlp projection := by
  have hp := coherentIso.rlp_cylinder_fst I
  let : Fibration projection := (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hp)
  have hInv : IsIso (toKanHomotopyCategory.map projection) :=
    isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms hp)
  exact ⟨walkingArrow_not_kan, fibration_exInfinity_map projection,
    (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration projection).2 hInv⟩

end

end LeanFormalizations.Quasicategories
