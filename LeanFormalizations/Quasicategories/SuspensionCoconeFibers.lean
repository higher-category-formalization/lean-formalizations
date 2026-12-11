module

public import LeanFormalizations.Quasicategories.CoconeFibersPushouts
public import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
public import LeanFormalizations.Quasicategories.MappingSpacesKan
public import LeanFormalizations.Quasicategories.RepresentableColimitCocones
public import LeanFormalizations.Quasicategories.SuspensionLoopSquares

import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

/-!
# Fixed-target cocones on a suspension span

The suspension span is the pushout of two copies of its defining edge
over their common source. The strict cocone fiber therefore has the
actual projections of the corresponding pullback. Source restriction
from the edge fiber is a Kan fibration in a quasicategory, and last-vertex
restriction lifts against all monomorphisms. As a consequence, the edge
fiber is contractible when the last vertex is initial. For a suspension
colimit cocone the actual mapping space out of its apex is equivalent to
this pullback of Kan fibrations.

See Lurie, *Higher Topos Theory*, Proposition 2.1.2.5, and *Higher Algebra*, §1.1.2.
See also Cnossen, *Stable Homotopy Theory and Higher Algebra*, Definition 4.1.6 and Lemma 4.1.7.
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

private theorem isPullback_coconeFiberRestrictTo
    {K L : SSet.{u}} {d : L ⟶ X} {d' : K ⟶ X} (k : K ⟶ L) (h : k ≫ d = d')
    (y : X _⦋0⦌) :
    IsPullback
      (pullback.fst (joinExtensionsProjection d) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
      (coconeFiberRestrictTo k h y)
      (joinExtensionsRestrictTo k h)
      (pullback.fst (joinExtensionsProjection d') (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) := by
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback _ _)
  · rw [coconeFiberRestrictTo_snd k h y, joinExtensionsRestrictTo_projection k h]
    exact IsPullback.of_hasPullback _ _
  · exact (coconeFiberRestrictTo_fst k h y).symm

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
  let k := SSet.stdSimplex.δ (1 : Fin 2)
  have h : leftFibrations (joinExtensionsRestrictTo k (edgeDiagram_source e)) := by
    change leftFibrations (joinExtensionsRestrict k p ≫ eqToHom (congrArg joinExtensions (edgeDiagram_source e)))
    exact leftFibrations.comp_mem _ _ (leftFibrations_joinExtensionsRestrict_of_mono k p)
      (rlp_of_isIso leftHornInclusions _)
  exact leftFibrations.of_isPullback (isPullback_coconeFiberRestrictTo k (edgeDiagram_source e) y) h

private def lastVertexHornIso : (Δ[0] : SSet.{u}) ≅ (Λ[1, 1] : SSet.{u}) := by
  have h : SSet.horn.{u} 1 1 = SSet.stdSimplex.face {0}ᶜ := by
    apply le_antisymm
    · rw [SSet.horn_eq_iSup]
      refine iSup_le fun j ↦ ?_
      have hj : j.val ≠ 1 := j.property
      have eq : j.val = 0 := by
        rcases j with ⟨j, _⟩
        fin_cases j <;> simp_all
      rw [eq]
    · exact SSet.face_le_horn (0 : Fin 2) 1 (by decide)
  exact SSet.stdSimplex.faceSingletonComplIso (0 : Fin 2) ≪≫ SSet.Subcomplex.eqToIso h.symm

private theorem lastVertexHornIso_hom_ι :
    lastVertexHornIso.{u}.hom ≫ (SSet.horn 1 1).ι = SSet.stdSimplex.δ (0 : Fin 2) := by
  dsimp [lastVertexHornIso]
  rw [Category.assoc, SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι,
    SSet.stdSimplex.faceSingletonComplIso_hom_ι]

private theorem rightAnodyneExtensions_lastVertex :
    rightAnodyneExtensions (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [← lastVertexHornIso_hom_ι]
  change rightFibrations.llp _
  apply rightFibrations.llp.comp_mem _ _ (llp_of_isIso rightFibrations _)
  intro E F f hf
  exact hf _ (rightHornInclusions.intro 1 (by decide))

private theorem edgeDiagram_target {x z : X _⦋0⦌} (e : SSet.Edge x z) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X) :=
  e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)

/-- Restrict the actual edge cocone with fixed target to the last vertex of its diagram. -/
def leftMappingSpaceOverEdgeToTarget {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    leftMappingSpaceOverEdge e y ⟶ leftMappingSpace z y :=
  coconeFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2)) (edgeDiagram_target e) y

/-- The last-vertex restriction between actual fixed-target fibers lifts against all
simplicial monomorphisms. -/
theorem rlp_monomorphisms_leftMappingSpaceOverEdgeToTarget [X.Quasicategory]
    {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (leftMappingSpaceOverEdgeToTarget e y) := by
  let p : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  let k := SSet.stdSimplex.δ (0 : Fin 2)
  have h : (monomorphisms SSet.{u}).rlp (joinExtensionsRestrictTo k (edgeDiagram_target e)) := by
    change (monomorphisms SSet.{u}).rlp
      (joinExtensionsRestrict k p ≫ eqToHom (congrArg joinExtensions (edgeDiagram_target e)))
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (rlp_monomorphisms_joinExtensionsRestrict_of_rightAnodyne k rightAnodyneExtensions_lastVertex p)
      (rlp_of_isIso _ _)
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_coconeFiberRestrictTo k (edgeDiagram_target e) y) h

/-- An edge ending at an initial vertex has a contractible fixed-target cocone space,
expressed by lifting against every simplicial monomorphism over the terminal simplicial set. -/
theorem leftMappingSpaceOverEdge_terminal_rlp_of_isInitial [X.Quasicategory]
    {x z : X _⦋0⦌} (e : SSet.Edge x z) (hz : IsInitial X z) (y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (terminal.from (leftMappingSpaceOverEdge e y)) := by
  have h : terminal.from (leftMappingSpaceOverEdge e y) =
      leftMappingSpaceOverEdgeToTarget e y ≫ terminal.from (leftMappingSpace z y) :=
    terminalIsTerminal.hom_ext _ _
  rw [h]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (rlp_monomorphisms_leftMappingSpaceOverEdgeToTarget e y)
    (leftMappingSpace_terminal_rlp_of_isInitial z y hz)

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


/-- The first projection of the actual repeated-edge pullback is a Kan fibration. -/
theorem fibration_suspensionSpanCoconeFiberToFirst [X.Quasicategory]
    {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    Fibration (suspensionSpanCoconeFiberToFirst e y) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback (isPullback_suspensionSpanCoconeFiber e y).flip
    ((SSet.modelCategoryQuillen.fibration_iff _).mp (fibration_leftMappingSpaceOverEdgeToSource e y))

/-- The second projection of the actual repeated-edge pullback is a Kan fibration. -/
theorem fibration_suspensionSpanCoconeFiberToSecond [X.Quasicategory]
    {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    Fibration (suspensionSpanCoconeFiberToSecond e y) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback (isPullback_suspensionSpanCoconeFiber e y)
    ((SSet.modelCategoryQuillen.fibration_iff _).mp (fibration_leftMappingSpaceOverEdgeToSource e y))

/-- The fixed-target edge cocone fiber is Kan in a quasicategory. -/
theorem leftMappingSpaceOverEdge_kanComplex [X.Quasicategory]
    {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    (leftMappingSpaceOverEdge e y).KanComplex := by
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  let : Fibration (leftMappingSpaceOverEdgeToSource e y) :=
    fibration_leftMappingSpaceOverEdgeToSource e y
  exact isFibrant_of_fibration (leftMappingSpaceOverEdgeToSource e y)

/-- The actual fixed-target cocone fiber of the repeated-edge span is Kan in a quasicategory. -/
theorem suspensionSpanCoconeFiber_kanComplex [X.Quasicategory]
    {x z : X _⦋0⦌} (e : SSet.Edge x z) (y : X _⦋0⦌) :
    (suspensionSpanCoconeFiber e y).KanComplex := by
  let : (leftMappingSpaceOverEdge e y).KanComplex := leftMappingSpaceOverEdge_kanComplex e y
  let : Fibration (suspensionSpanCoconeFiberToFirst e y) :=
    fibration_suspensionSpanCoconeFiberToFirst e y
  exact isFibrant_of_fibration (suspensionSpanCoconeFiberToFirst e y)

/-- Mapping out of the chosen colimit apex of a repeated-edge span ending at an initial
vertex gives the actual Kan pullback of the two contractible fixed-target edge cocone
spaces. The comparison is the section of apex restriction followed by span restriction. -/
theorem exists_suspensionCoconeRepresentableKanPullback [X.Quasicategory]
    {x z : X _⦋0⦌} (e : SSet.Edge x z) (hz : IsInitial X z)
    {c : (joinExtensions (suspensionSpan e.edge)) _⦋0⦌}
    (hc : IsColimitCocone (suspensionSpan e.edge) c) (y : X _⦋0⦌) :
    ∃ s : leftMappingSpace (colimitCoconeApex (suspensionSpan e.edge) c) y ⟶
        pullback (joinExtensionsProjection (undercategoryCoconeDiagram (suspensionSpan e.edge) c))
          (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X),
      s ≫ colimitCoconeApexRestrictionAtVertex (suspensionSpan e.edge) c y = 𝟙 _ ∧
      SSet.categoricalEquivalences
        (s ≫ colimitCoconeRestrictionAtVertex (suspensionSpan e.edge) c y) ∧
      IsPullback (suspensionSpanCoconeFiberToFirst e y) (suspensionSpanCoconeFiberToSecond e y)
        (leftMappingSpaceOverEdgeToSource e y) (leftMappingSpaceOverEdgeToSource e y) ∧
      (suspensionSpanCoconeFiber e y).KanComplex ∧
      Fibration (leftMappingSpaceOverEdgeToSource e y) ∧
      (monomorphisms SSet.{u}).rlp (terminal.from (leftMappingSpaceOverEdge e y)) := by
  obtain ⟨s, hs, he⟩ := exists_colimitCoconeRepresentableComparison hc y
  exact ⟨s, hs, he, isPullback_suspensionSpanCoconeFiber e y,
    suspensionSpanCoconeFiber_kanComplex e y, fibration_leftMappingSpaceOverEdgeToSource e y,
    leftMappingSpaceOverEdge_terminal_rlp_of_isInitial e hz y⟩

end

end LeanFormalizations.Quasicategories
