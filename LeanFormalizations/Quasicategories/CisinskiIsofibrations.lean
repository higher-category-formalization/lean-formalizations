module

public import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
public import LeanFormalizations.Quasicategories.HornRestrictionAndSeparateInverse

/-!
# Cisinski's prescribed-source isofibrations

Definition 3.3.15 uses the separate inverse triangles from Definition 1.5.1.
Over a quasicategory this is the coherent interval lifting test.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- An edge with two separate inverse triangles lifts exactly from the
prescribed source vertex, with two inverse triangles for the lifted edge. -/
def LiftsSeparateInverseEdges {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ (a : (Δ[0] : SSet.{u}) ⟶ X) (e : (Δ[1] : SSet.{u}) ⟶ Y),
    a ≫ p = stdSimplex.δ (1 : Fin 2) ≫ e →
    hasSeparateInverseTriangles (Edge.mk' (yonedaEquiv e)) →
    ∃ l : (Δ[1] : SSet.{u}) ⟶ X,
      stdSimplex.δ (1 : Fin 2) ≫ l = a ∧ l ≫ p = e ∧
        hasSeparateInverseTriangles (Edge.mk' (yonedaEquiv l))

/-- Cisinski's isofibration condition on simplicial maps. -/
def cisinskiIsofibrations : MorphismProperty SSet.{u} :=
  fun _ _ p => InnerFibration p ∧ LiftsSeparateInverseEdges p

/-- Over a quasicategory the literal separate-inverse test agrees with
the coherent interval test. The domain is a quasicategory by inner fibrancy. -/
theorem cisinskiIsofibrations_iff_quasicategoryIsofibrations {X Y : SSet.{u}}
    [Y.Quasicategory] (p : X ⟶ Y) :
    cisinskiIsofibrations p ↔ quasicategoryIsofibrations p := by
  rw [quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges]
  change InnerFibration p ∧ LiftsSeparateInverseEdges p ↔
    InnerFibration p ∧ LiftsEquivalenceEdges p
  apply and_congr_right
  intro hp
  let : InnerFibration p := hp
  let : X.Quasicategory := quasicategory_of_innerFibration p
  simp only [LiftsSeparateInverseEdges, LiftsEquivalenceEdges, separateInverseTriangles_iff_invStruct]

end LeanFormalizations.Quasicategories
