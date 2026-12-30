module

import RiehlVerity.Quasicategories.RelativeTerminalLift

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.RelativeTerminalTests

/-- The bottom arrow goes from 0 to 1 and is prescribed exactly. -/
theorem dimension_one :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ Δ[1],
      (boundary 1).ι ≫ l = (boundary 1).ι ∧ l ≫ 𝟙 _ = 𝟙 _ :=
  relative_terminal_lift (𝟙 _) (quasicategoryIsofibrations.id_mem _) (fun _ h ↦ h)
    (boundary 1).ι (𝟙 _) rfl isFinal_stdSimplexOne_one

/-- Test with arbitrary pullback diagrams. The two component fillers
must agree strictly in the base for this to work. -/
theorem pullback_final {E B X : SSet.{u}} (p : E ⟶ B) [InnerFibration p] (q : X ⟶ B)
    (t : (pullback p q) _⦋0⦌)
    (he : IsFinal E ((pullback.fst p q).app _ t))
    (hx : IsFinal X ((pullback.snd p q).app _ t))
    (hb : IsFinal B (p.app _ ((pullback.fst p q).app _ t))) :
    IsFinal (pullback p q) t := by
  intro n u hu
  obtain ⟨v, hv⟩ := hx n (u ≫ pullback.snd p q) (by rw [NatTrans.comp_app, comp_apply, hu])
  have e : (u ≫ pullback.fst p q) ≫ p = (boundary (n + 1)).ι ≫ v ≫ q := by
    rw [← Category.assoc (boundary (n + 1)).ι, hv, Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨l, hl, h⟩ := relative_final_lift p _ _ e
    (by rw [NatTrans.comp_app, comp_apply, hu]; exact he)
    (by rw [NatTrans.comp_app, comp_apply, hu]; exact hb)
  refine ⟨pullback.lift l v h, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, hl]
  · rw [Category.assoc, pullback.lift_snd, hv]

/-- The first outer horn is also covered by the general pushout. -/
theorem first_outer :
    IsPushout (missingFaceBoundary.{u} (0 : Fin 2)) (boundary 0).ι
      (hornBoundaryInclusion 0) (boundary.ι 0) :=
  hornBoundary_isPushout _

end LeanFormalizations.Quasicategories.RelativeTerminalTests
