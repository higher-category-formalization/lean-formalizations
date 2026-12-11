module

public import LeanFormalizations.Quasicategories.CartesianEdges
public import LeanFormalizations.Quasicategories.JoinHornAnodyneExtensions
public import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

/-!
# Cartesian fibrations and right fibrations

The cartesian marking uses the actual terminal-endpoint comparison.
The right one-horn inclusion agrees with the terminal coface, so a right
fibration supplies a cartesian lift over any edge with prescribed target.

[HTT Definition 2.4.2.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L301-L310)
[HTT Proposition 2.4.2.4 (2) implies (1)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L335-L352)
-/

open CategoryTheory MorphismProperty
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- A cartesian fibration is an inner fibration with a cartesian lift of each
base edge with prescribed target. -/
@[expose]
def cartesianFibrations : MorphismProperty SSet.{u} := fun X Y p ↦
  innerFibrations p ∧
    ∀ (x : (Δ[0] : SSet.{u}) ⟶ X) (g : (Δ[1] : SSet.{u}) ⟶ Y),
      x ≫ p = stdSimplex.δ (0 : Fin 2) ≫ g →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ X,
        stdSimplex.δ (0 : Fin 2) ≫ e = x ∧ e ≫ p = g ∧ IsCartesianEdge p e

/-- Every edge of a right fibration satisfies the cartesian lifting condition. -/
theorem isCartesianEdge_of_rightFibrations {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p e := by
  let j := (horn 1 (1 : Fin 2)).ι
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  let i := leftJoinExtensionsRelativeComparisonIsoOfReindex
    terminalHornIso.{u}.hom (𝟙 (Δ[1] : SSet.{u})) k j
    (terminalHornIso_hom_ι.trans (Category.comp_id k).symm) e e (Category.id_comp e) p
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff i).1
    (rlp_monomorphisms_leftJoinExtensionsRelativeComparison_horn_of_rightFibration p hp 1 e)

/-- Every right fibration is a cartesian fibration. -/
theorem cartesianFibrations_of_rightFibrations {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) : cartesianFibrations p := by
  refine ⟨rightFibrations_le_innerFibrations _ hp, ?_⟩
  intro x g h
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  let j := (horn 1 (1 : Fin 2)).ι
  have hLift : HasLiftingProperty k p :=
    (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk' k j terminalHornIso (Iso.refl _) (by
        simpa only [Iso.refl_hom, Category.comp_id] using terminalHornIso_hom_ι)) p).2
      (hp j (rightHornInclusions.intro 1 (by decide)))
  let sq : CommSq x k p g := ⟨h⟩
  obtain ⟨lift⟩ := (hLift.sq_hasLift sq).exists_lift
  exact ⟨lift.l, lift.fac_left, lift.fac_right, isCartesianEdge_of_rightFibrations p hp lift.l⟩


end LeanFormalizations.Quasicategories
