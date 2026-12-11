module

public import LeanFormalizations.Quasicategories.CoconeFibersPushouts
public import LeanFormalizations.Quasicategories.MappingSpacesKan
public import LeanFormalizations.Quasicategories.SuspensionLoopSquares

import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

/-!
# Fixed-target cocones on a suspension span

The suspension span is the pushout of two copies of its defining edge
over their common source. The strict cocone fiber therefore has the
actual projections of the corresponding pullback. Source restriction
from the edge fiber is a Kan fibration in a quasicategory.

See Lurie, *Higher Algebra*, §1.1.2 and Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Definition 4.1.6 and Lemma 4.1.7.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {X : SSet.{u}}

/-- The strict fiber of the actual undercategory of an edge over a fixed target. -/
@[expose]
def leftMappingSpaceOverEdge {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) : SSet.{u} :=
  pullback (joinExtensionsProjection (SSet.yonedaEquiv.symm e.edge))
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)

private theorem edgeDiagram_source {x z : X _⦋0⦌} (e : SSet.Edge x z) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
  e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x)

/-- Restrict the actual edge cocone with fixed target to its source vertex. -/
def leftMappingSpaceOverEdgeToSource {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    leftMappingSpaceOverEdge e y ⟶ leftMappingSpace x y :=
  coconeFiberRestrictTo (SSet.stdSimplex.δ (1 : Fin 2)) (edgeDiagram_source e) y

/-- The source restriction between the actual fixed-target fibers is a Kan fibration. -/
theorem fibration_leftMappingSpaceOverEdgeToSource [X.Quasicategory]
    {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    Fibration (leftMappingSpaceOverEdgeToSource e y) := by
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  apply fibration_of_leftFibrations_of_kanComplex
  let p : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  let s : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
  let k := SSet.stdSimplex.δ (1 : Fin 2)
  let π := joinExtensionsProjection p
  let π' := joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  let m := joinExtensionsRestrictTo k (edgeDiagram_source e)
  have h : leftFibrations m := by
    change leftFibrations (joinExtensionsRestrict k p ≫ eqToHom (congrArg joinExtensions (edgeDiagram_source e)))
    exact leftFibrations.comp_mem _ _ (leftFibrations_joinExtensionsRestrict_of_mono k p)
      (rlp_of_isIso leftHornInclusions _)
  let r : pullback π s ⟶ pullback π' s := coconeFiberRestrictTo k (edgeDiagram_source e) y
  have pb : IsPullback (pullback.fst π s) r m (pullback.fst π' s) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback π' s)
    · have hs : r ≫ pullback.snd π' s = pullback.snd π s :=
        coconeFiberRestrictTo_snd k (edgeDiagram_source e) y
      have hm : m ≫ π' = π := joinExtensionsRestrictTo_projection k (edgeDiagram_source e)
      rw [hs, hm]
      exact IsPullback.of_hasPullback _ _
    · exact (coconeFiberRestrictTo_fst k (edgeDiagram_source e) y).symm
  exact leftFibrations.of_isPullback pb h

/-- The strict cocone fiber of the actual suspension span at a fixed target. -/
def suspensionSpanCoconeFiber {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) : SSet.{u} :=
  pullback (joinExtensionsProjection (suspensionSpan e.edge)) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)

/-- Restrict a suspension cocone to its first defining edge. -/
def suspensionSpanCoconeFiberToFirst {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    suspensionSpanCoconeFiber e y ⟶ leftMappingSpaceOverEdge e y :=
  coconeFiberRestrictTo SSet.horn₂₀.ι₀₁ (suspensionSpan_legs e.edge).1 y

/-- Restrict a suspension cocone to its second defining edge. -/
def suspensionSpanCoconeFiberToSecond {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    suspensionSpanCoconeFiber e y ⟶ leftMappingSpaceOverEdge e y :=
  coconeFiberRestrictTo SSet.horn₂₀.ι₀₂ (suspensionSpan_legs e.edge).2 y

/-- The strict suspension cocone fiber is the actual pullback of the two edge restrictions. -/
theorem isPullback_suspensionSpanCoconeFiber {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    IsPullback (suspensionSpanCoconeFiberToFirst e y) (suspensionSpanCoconeFiberToSecond e y)
      (leftMappingSpaceOverEdgeToSource e y) (leftMappingSpaceOverEdgeToSource e y) :=
  isPullback_coconeFiberRestrictTo_of_isPushout SSet.horn₂₀.isPushout
    (suspensionSpan_legs e.edge).1 (suspensionSpan_legs e.edge).2 (edgeDiagram_source e) (edgeDiagram_source e) y

end

end LeanFormalizations.Quasicategories
