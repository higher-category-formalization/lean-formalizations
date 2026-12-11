module

public import LeanFormalizations.Quasicategories.CartesianFibrations
public import LeanFormalizations.Quasicategories.CartesianLastOuterHorn

/-!
# The all-edge criterion for right fibrations

The prescribed target supplies the right one-horn lift. In larger
dimensions the actual final marked edge supplies the last outer horn
lift, and inner horns lift by the inner-fibration premise.

[HTT Proposition 2.4.2.4 (1)–(2)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L335-L352)
-/

open CategoryTheory MorphismProperty
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Right fibrations are exactly the cartesian fibrations in which every edge
is cartesian. -/
theorem rightFibrations_iff_cartesianFibrations_and_all_edges {X Y : SSet.{u}} (p : X ⟶ Y) :
    rightFibrations p ↔ cartesianFibrations p ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e := by
  constructor
  · intro hp
    exact ⟨cartesianFibrations_of_rightFibrations p hp, isCartesianEdge_of_rightFibrations p hp⟩
  · rintro ⟨⟨hInner, hTargets⟩, hEdges⟩ _ _ _ @⟨n, i, hi⟩
    by_cases hLast : i = Fin.last (n + 1)
    · subst i
      cases n with
      | zero =>
        let k := stdSimplex.δ.{u} (0 : Fin 2)
        let j := (horn 1 (1 : Fin 2)).ι
        have hLift : HasLiftingProperty k p := ⟨fun {x g} sq ↦ by
          obtain ⟨e, hTarget, hBase, _⟩ := hTargets x g sq.w
          exact CommSq.HasLift.mk' ⟨e, hTarget, hBase⟩⟩
        exact (HasLiftingProperty.iff_of_arrow_iso_left
          (Arrow.isoMk' k j terminalHornIso (Iso.refl _) (by
            simpa only [Iso.refl_hom, Category.comp_id] using terminalHornIso_hom_ι)) p).1 hLift
      | succ n =>
        have hn : 0 + n + 2 = n + 1 + 1 := by omega
        have hLift : HasLiftingProperty (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p :=
          ⟨fun {d _} sq ↦
            (isCartesianEdge_iff_hasLift_lastOuterHorn p (lastOuterHornFinalEdge n ≫ d)).1
              (hEdges _) n sq rfl⟩
        exact Eq.mp (congrArg (fun d ↦ HasLiftingProperty (horn d (Fin.last d)).ι p) hn) hLift
    · exact hInner _ (horn_ι_mem_innerHornInclusions hi (lt_of_le_of_ne (Fin.le_last _) hLast))

end LeanFormalizations.Quasicategories
