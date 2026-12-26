module

import LeanFormalizations.Quasicategories.KanSquareReplacementMoving
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns

/-! A nonfibrant corner distinguishes the raw existential test from the test after
functorial Kan replacement. The final vertex of the interval is a Kan-local equivalence,
but there is no directed simplicial edge from that vertex back to the initial one. -/

open CategoryTheory Limits SSet HomotopicalAlgebra Opposite
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories KanSquare
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.KanSquareBoundaryTests
noncomputable section
set_option backward.isDefEq.respectTransparency false
private abbrev T := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev first : T ⟶ I := stdSimplex.δ 1
private abbrev last : T ⟶ I := stdSimplex.δ 0
private abbrev squash : I ⟶ T := stdSimplex.isTerminalObj₀.from _
private theorem start_end (v : T ⟶ I) : v ≫ squash = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
private abbrev sq : CommSq (𝟙 T) last (𝟙 T) squash := ⟨(Category.id_comp _).trans (start_end last).symm⟩

private theorem noReversal (e : I ⟶ I) (a : first ≫ e = last) (b : last ≫ e = first) : False := by
  have h := stdSimplex.monotone_apply (SSet.yonedaEquiv e) (show (0 : Fin 2) ≤ 1 by decide)
  have low := congrArg SSet.yonedaEquiv a
  have high := congrArg SSet.yonedaEquiv b
  rw [first, stdSimplex.yonedaEquiv_δ_comp, last, stdSimplex.δ_zero_eq_const,SSet.yonedaEquiv_const] at low
  rw [last, stdSimplex.yonedaEquiv_δ_comp, first, stdSimplex.δ_one_eq_const,SSet.yonedaEquiv_const] at high
  change stdSimplex.obj₀Equiv (I.δ 1 (SSet.yonedaEquiv e)) ≤ stdSimplex.obj₀Equiv (I.δ 0 (SSet.yonedaEquiv e)) at h
  rw [low,high,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

private theorem fails : ¬ IsHomotopyCartesian (𝟙 T) last (𝟙 T) squash := by
  intro h
  obtain ⟨R,r,_,⟨H⟩⟩ := h.exists_gap
  let z : T ⟶ pullback R.p squash := pullback.lift R.i first (R.fac.trans (start_end first).symm)
  let line := lift (squash ≫ z) (𝟙 I)
  have left : first ≫ line = z ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [line,Category.assoc,CartesianMonoidalCategory.lift_fst,ι₀_fst,Category.comp_id]
      rw [← Category.assoc, start_end, Category.id_comp]
    · simp [line,first,stdSimplex.δ_one_eq_const]
  have right : last ≫ line = z ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [line,Category.assoc,CartesianMonoidalCategory.lift_fst,ι₁_fst,Category.comp_id]
      rw [← Category.assoc, start_end, Category.id_comp]
    · simp [line,last,stdSimplex.δ_zero_eq_const]
  let e : I ⟶ I := line ≫ H.h ≫ pullback.snd R.p squash
  apply noReversal e
  · change first ≫ line ≫ _ ≫ _ = _
    rw [← Category.assoc first, left, Category.assoc, H.h₀_assoc, Category.assoc]
    change z ≫ r ≫ pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (z ≫ r) (𝟙 _), Category.id_comp]
  · change last ≫ line ≫ _ ≫ _ = _
    rw [← Category.assoc last, right, Category.assoc, H.h₁_assoc, Category.id_comp]
    exact pullback.lift_snd ..

private theorem passes_after : AfterKan (𝟙 T) last (𝟙 T) squash := by
  let _ := isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne.{0}
  let _ : IsIso (toKanHomotopyCategory.map squash) := by
    apply (isIso_comp_left_iff (toKanHomotopyCategory.map first) _).1
    rw [← toKanHomotopyCategory.map_comp, start_end, toKanHomotopyCategory.map_id]; infer_instance
  have h : AfterKan (𝟙 T) (𝟙 T) (𝟙 T) (𝟙 T) := by
    simp only [AfterKan,kanReplacement.map_id]
    exact of_isPullback IsPullback.of_id_fst
  exact (afterKan_moving sq (show CommSq (𝟙 T) (𝟙 T) (𝟙 T) (𝟙 T) from ⟨rfl⟩)
    (𝟙 T) (𝟙 T) squash (𝟙 T) rfl rfl rfl ((start_end last).trans (Category.id_comp _).symm)).2 h

example : AfterKan (𝟙 T) last (𝟙 T) squash ∧ ¬ IsHomotopyCartesian (𝟙 T) last (𝟙 T) squash :=
  ⟨passes_after,fails⟩

end
end LeanFormalizations.Quasicategories.KanSquareBoundaryTests
