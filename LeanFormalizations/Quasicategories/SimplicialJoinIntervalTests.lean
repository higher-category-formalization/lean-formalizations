module

import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev mixedEdge : (Δ[1] : SSet.{u}) ⟶ simplicialJoin Δ[0] Δ[0] :=
  (simplicialJoinStdIso 0 0).inv

private theorem mixedEdge_color :
    mixedEdge.{u} ≫ simplicialJoinColor Δ[0] Δ[0] = 𝟙 Δ[1] := by
  have hp : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hi : (𝟙 (Δ[0] : SSet.{u})) ×ₘ (𝟙 (Δ[0] : SSet.{u})) = 𝟙 (Δ[0], Δ[0]) := rfl
  rw [simplicialJoinColor_eq, hp, hi, simplicialJoinBifunctor.map_id, Category.id_comp]
  exact Iso.inv_hom_id _

private theorem id_ne_constant (i j : Fin 2) (h : j ≠ i) :
    (𝟙 (Δ[1] : SSet.{u})) ≠ SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  intro eq
  have he := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦
    (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f) eq
  rw [Category.comp_id, SSet.comp_const] at he
  apply h
  exact stdSimplex.obj₀Equiv.symm.injective (by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv he)

-- The mixed edge has identity coordinate and cannot belong to either endpoint fiber.
example : ¬ ∃ a, mixedEdge.{u} = a ≫ simplicialJoinInl Δ[0] Δ[0] := by
  rintro ⟨a, ha⟩
  have h := congrArg (fun f ↦ f ≫ simplicialJoinColor Δ[0] Δ[0]) ha
  rw [mixedEdge_color, Category.assoc, simplicialJoinInl_color] at h
  simp only [stdSimplex.δ_one_eq_const, SSet.comp_const] at h
  exact id_ne_constant 0 1 (by decide) h

example : ¬ ∃ a, mixedEdge.{u} = a ≫ simplicialJoinInr Δ[0] Δ[0] := by
  rintro ⟨a, ha⟩
  have h := congrArg (fun f ↦ f ≫ simplicialJoinColor Δ[0] Δ[0]) ha
  rw [mixedEdge_color, Category.assoc, simplicialJoinInr_color] at h
  simp only [stdSimplex.δ_zero_eq_const, SSet.comp_const] at h
  exact id_ne_constant 1 0 (by decide) h

-- Removing a factor removes its fiber, and the other fiber remains the corresponding factor.
example (Y : SSet.{u}) :
    IsPullback (simplicialJoinInl (⊥_ SSet.{u}) Y)
      (stdSimplex.isTerminalObj₀.from (⊥_ SSet.{u})) (simplicialJoinColor (⊥_ SSet.{u}) Y)
      (stdSimplex.δ (1 : Fin 2)) :=
  isPullback_simplicialJoinInl_color _ _

example (Y : SSet.{u}) :
    IsPullback (simplicialJoinInr (⊥_ SSet.{u}) Y)
      (stdSimplex.isTerminalObj₀.from Y) (simplicialJoinColor (⊥_ SSet.{u}) Y)
      (stdSimplex.δ (0 : Fin 2)) :=
  isPullback_simplicialJoinInr_color _ _

end

end LeanFormalizations.Quasicategories
