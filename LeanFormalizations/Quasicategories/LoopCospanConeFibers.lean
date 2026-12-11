module

public import LeanFormalizations.Quasicategories.ConeFibersPushouts
public import LeanFormalizations.Quasicategories.RepresentableLimitCones
public import LeanFormalizations.Quasicategories.RightEdgeConeFibrations
public import LeanFormalizations.Quasicategories.SuspensionLoopSquares

import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Fixed-source cones on a loop cospan

The strict cone fiber of the repeated-edge loop cospan is the pullback
of the two actual edge cone fibers over restriction to the common target.
In a quasicategory these are Kan fibrations. For a limit cone of a
repeated edge from a final vertex, the comparison from the mapping
space into the limit is a categorical equivalence to this Kan pullback
of two contractible spaces.

See Lurie, *Higher Topos Theory*, Proposition 1.2.2.3 and Definition
1.2.13.4, and Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Definition 4.1.6 and Lemma 4.1.7.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {X : SSet.{u}}

private theorem edgeDiagram_target {z y : X _⦋0⦌} (e : SSet.Edge z y) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) :=
  e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)

/-- The actual loop cospan cone fiber at a fixed source. -/
@[expose]
def loopCospanConeFiber (x : X _⦋0⦌) {z y : X _⦋0⦌} (e : SSet.Edge z y) : SSet.{u} :=
  pullback (leftJoinExtensionsProjection (loopCospan e.edge))
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

/-- Restriction of the loop cone to its first edge. -/
def loopCospanConeFiberToFirst (x : X _⦋0⦌) {z y : X _⦋0⦌} (e : SSet.Edge z y) :
    loopCospanConeFiber x e ⟶ rightMappingSpaceOverEdge x e :=
  coneFiberRestrictTo SSet.horn₂₂.ι₀₂ (loopCospan_legs e.edge).1 x

/-- Restriction of the loop cone to its second edge. -/
def loopCospanConeFiberToSecond (x : X _⦋0⦌) {z y : X _⦋0⦌} (e : SSet.Edge z y) :
    loopCospanConeFiber x e ⟶ rightMappingSpaceOverEdge x e :=
  coneFiberRestrictTo SSet.horn₂₂.ι₁₂ (loopCospan_legs e.edge).2 x

/-- The actual loop cone fiber is the pullback over the common target of the two edges. -/
theorem isPullback_loopCospanConeFiber (x : X _⦋0⦌) {z y : X _⦋0⦌} (e : SSet.Edge z y) :
    IsPullback (loopCospanConeFiberToFirst x e) (loopCospanConeFiberToSecond x e)
      (rightMappingSpaceOverEdgeToTarget x e) (rightMappingSpaceOverEdgeToTarget x e) := by
  rw [rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
  exact isPullback_coneFiberRestrictTo_of_isPushout SSet.horn₂₂.isPushout
    (loopCospan_legs e.edge).1 (loopCospan_legs e.edge).2 (edgeDiagram_target e) (edgeDiagram_target e) x

/-- The first projection of the actual repeated-edge pullback is a Kan fibration. -/
theorem fibration_loopCospanConeFiberToFirst [X.Quasicategory]
    (x : X _⦋0⦌) {z y : X _⦋0⦌} (e : SSet.Edge z y) :
    Fibration (loopCospanConeFiberToFirst x e) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback (isPullback_loopCospanConeFiber x e).flip
    ((SSet.modelCategoryQuillen.fibration_iff _).mp (fibration_rightMappingSpaceOverEdgeToTarget x e))

/-- The second projection of the actual repeated-edge pullback is a Kan fibration. -/
theorem fibration_loopCospanConeFiberToSecond [X.Quasicategory]
    (x : X _⦋0⦌) {z y : X _⦋0⦌} (e : SSet.Edge z y) :
    Fibration (loopCospanConeFiberToSecond x e) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback (isPullback_loopCospanConeFiber x e)
    ((SSet.modelCategoryQuillen.fibration_iff _).mp (fibration_rightMappingSpaceOverEdgeToTarget x e))

/-- The fixed-source edge cone fiber is Kan in a quasicategory. -/
theorem rightMappingSpaceOverEdge_kanComplex [X.Quasicategory]
    (x : X _⦋0⦌) {z y : X _⦋0⦌} (e : SSet.Edge z y) :
    (rightMappingSpaceOverEdge x e).KanComplex := by
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : Fibration (rightMappingSpaceOverEdgeToTarget x e) :=
    fibration_rightMappingSpaceOverEdgeToTarget x e
  exact isFibrant_of_fibration (rightMappingSpaceOverEdgeToTarget x e)

/-- The actual fixed-source cone fiber of the repeated-edge cospan is Kan. -/
theorem loopCospanConeFiber_kanComplex [X.Quasicategory]
    (x : X _⦋0⦌) {z y : X _⦋0⦌} (e : SSet.Edge z y) :
    (loopCospanConeFiber x e).KanComplex := by
  let : (rightMappingSpaceOverEdge x e).KanComplex := rightMappingSpaceOverEdge_kanComplex x e
  let : Fibration (loopCospanConeFiberToFirst x e) := fibration_loopCospanConeFiberToFirst x e
  exact isFibrant_of_fibration (loopCospanConeFiberToFirst x e)

/-- Mapping into the chosen limit apex of a repeated-edge cospan starting at a final
vertex gives the actual Kan pullback of the two contractible fixed-source edge cone
spaces. The comparison is the section of apex restriction followed by cospan restriction. -/
theorem exists_loopConeRepresentableKanPullback [X.Quasicategory]
    (x : X _⦋0⦌) {z y : X _⦋0⦌} (e : SSet.Edge z y) (hz : IsFinal X z)
    {c : (leftJoinExtensions (loopCospan e.edge)) _⦋0⦌}
    (hc : IsLimitCone (loopCospan e.edge) c) :
    ∃ s : rightMappingSpace x (limitConeApex (loopCospan e.edge) c) ⟶
        pullback (leftJoinExtensionsProjection (overcategoryConeDiagram (loopCospan e.edge) c))
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
      s ≫ limitConeApexRestrictionAtVertex (loopCospan e.edge) c x = 𝟙 _ ∧
      SSet.categoricalEquivalences
        (s ≫ limitConeRestrictionAtVertex (loopCospan e.edge) c x) ∧
      IsPullback (loopCospanConeFiberToFirst x e) (loopCospanConeFiberToSecond x e)
        (rightMappingSpaceOverEdgeToTarget x e) (rightMappingSpaceOverEdgeToTarget x e) ∧
      (loopCospanConeFiber x e).KanComplex ∧
      Fibration (rightMappingSpaceOverEdgeToTarget x e) ∧
      (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpaceOverEdge x e)) := by
  obtain ⟨s, hs, he⟩ := exists_limitConeRepresentableComparison hc x
  exact ⟨s, hs, he, isPullback_loopCospanConeFiber x e,
    loopCospanConeFiber_kanComplex x e, fibration_rightMappingSpaceOverEdgeToTarget x e,
    rightMappingSpaceOverEdge_terminal_rlp_of_isFinal x e hz⟩

end

end LeanFormalizations.Quasicategories
