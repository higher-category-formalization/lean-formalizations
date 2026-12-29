module

import RiehlVerity.InfinityCosmos.RelativeTerminalFiber
import LeanFormalizations.Quasicategories.FilteredDiagrams

/-!
# Prescribed edge and a non-discrete fiber

Fix the entire edge downstairs in the first test. In the second, the
fiber of the map to the point is the walking arrow itself.
-/

open CategoryTheory Limits SSet MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.InfinityCosmos.RelativeTerminalFiberTests

open HomotopyTwoCategory Quasicategories TerminalSlice

noncomputable section

private abbrev I : QCat.{0} :=
  ⟨Δ[1], (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory⟩

private abbrev y : I.obj _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

private theorem edge :
    ∃ l : I.obj ⟶ I.obj, (boundary 1).ι ≫ l = (boundary 1).ι ∧ l ≫ 𝟙 _ = 𝟙 I.obj := by
  refine RelativeTerminal.lift (𝟙 I) (quasicategoryIsofibrations.id_mem I.obj)
    ?_ (boundary 1).ι (𝟙 I.obj) rfl ?_
  · intro z h
    erw [Category.comp_id]
    exact h
  · exact (terminal_iff_final I _).mpr isFinal_stdSimplexOne_one

private theorem square {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) :
    IsPullback (𝟙 X) f f (𝟙 Y) :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

private theorem fiber :
    ∃ z : point ⟶ I, z ≫ 𝟙 I = pick I y ∧ z ≫ pt.from I = 𝟙 point ∧
      Nonempty (Bicategory.Adjunction (ofHom (pt.from I)) (ofHom z)) := by
  have s : IsPullback (𝟙 I) (pt.from I) (pt.from I) (pick I y ≫ pt.from I) := by
    rw [show pick I y ≫ pt.from I = 𝟙 point from pt.hom_ext _ _]
    exact square (pt.from I)
  refine RelativeTerminal.fiber (pt.from I) (quasicategoryInfinityCosmos.isofibration_to_terminal
    pt _) ?_ (pick I y) ((terminal_iff_final I y).mpr isFinal_stdSimplexOne_one) s
  intro z _
  unfold IsTerminalElement
  rw [show z ≫ pt.from I = 𝟙 point from pt.hom_ext _ _,
    show pt.from point.{0} = 𝟙 point from pt.hom_ext _ _]
  exact ⟨Bicategory.Adjunction.id _⟩

end

end LeanFormalizations.InfinityCosmos.RelativeTerminalFiberTests
