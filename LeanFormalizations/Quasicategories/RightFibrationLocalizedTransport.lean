module

public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.RightFibrationEdgeFiberTransport
public import LeanFormalizations.Quasicategories.RightFibrationTransportClass
import LeanFormalizations.Quasicategories.LeftFibrationSmooth

/-!
# The localized reverse edge-fiber triangle

For a right fibration over a simplicial set, apply Kan replacement to the
literal pullback over an edge. The canonical reverse transport class makes
the triangle with the two actual vertex inclusions commute. The initial
inclusion (coface `δ 1`) is left anodyne and hence gives the inverse needed
to recover the transport from the terminal inclusion (coface `δ 0`).

This is the local comparison in [Cisinski, *Higher Categories and Homotopical
Algebra*, Lemma 4.6.9](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=195).
It does not construct a derived base-change functor on right fibrations or
prove the local constancy criterion of Theorem 4.6.10.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories
open SSet

/-- The literal initial edge-fiber inclusion is left anodyne. -/
theorem leftAnodyneExtensions_edgeVertexFiberInclusion_initial {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    leftAnodyneExtensions (edgeVertexFiberInclusion p g 1) := by
  let d : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let i : Over.mk (d ≫ g) ⟶ Over.mk g := Over.homMk d rfl
  let a := pullbackSymmetry p (d ≫ g)
  let b := pullbackSymmetry p g
  let m := ((Over.pullback p).map i).left
  have hm : leftAnodyneExtensions m :=
    leftAnodyne_pullback_of_rightFibrations hp i leftAnodyneExtensions_initialEndpoint
  have h : a.hom ≫ m ≫ b.inv = edgeVertexFiberInclusion p g 1 := by
    apply pullback.hom_ext
    · simp [a, b, m, i, d, Category.assoc]
    · simp [a, b, m, i, d, Category.assoc]
  rw [← h]
  exact leftFibrations.llp.comp_mem _ _ (llp_of_isIso _ _)
    (leftFibrations.llp.comp_mem _ _ hm (llp_of_isIso _ _))

namespace KanHomotopyCategory

/-- The class of the actual vertex inclusion followed by the Kan replacement unit. -/
@[expose]
noncomputable def localizedEdgeVertexInclusion {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) (i : Fin 2) :
    rightVertexFiber p hp (stdSimplex.δ i ≫ g) ⟶ replacementClassObj (pullback p g) :=
  classOf (edgeVertexFiberInclusion p g i ≫ kanReplacementUnit.app (pullback p g))

/-- The same class is the canonical Kan comparison of the fiber followed by
the localization functor applied to the literal inclusion. -/
theorem localizedEdgeVertexInclusion_eq_map {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) (i : Fin 2) :
    localizedEdgeVertexInclusion p hp g i =
      (classOf (kanReplacementUnit.app (pullback p (stdSimplex.δ i ≫ g))) :
        rightVertexFiber p hp (stdSimplex.δ i ≫ g) ⟶
          replacementClassObj (pullback p (stdSimplex.δ i ≫ g))) ≫
        toKanHomotopyCategory.map (edgeVertexFiberInclusion p g i) := by
  let A := rightVertexFiber p hp (stdSimplex.δ i ≫ g)
  let B := replacementClassObj (pullback p g)
  let C := replacementClassObj (pullback p (stdSimplex.δ i ≫ g))
  let j := edgeVertexFiberInclusion p g i
  change classOf (X := A) (Y := B) (j ≫ kanReplacementUnit.app _) =
    classOf (X := A) (Y := C) (kanReplacementUnit.app _) ≫
      classOf (X := C) (Y := B) (kanReplacement.map j)
  exact (congrArg (classOf (X := A) (Y := B)) (kanReplacementUnit.naturality j)).trans
    (classOf_comp (X := A) (Y := C) (Z := B) _ _)

/-- The canonical reverse class commutes with the two localized actual fiber inclusions. -/
theorem reverseEdgeTransport_localized_triangle {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    reverseEdgeTransport p hp g ≫ localizedEdgeVertexInclusion p hp g 1 =
      localizedEdgeVertexInclusion p hp g 0 := by
  obtain ⟨s, hs, ⟨H⟩⟩ := exists_rightFibrationEdgeFiberTransportHomotopy p hp g
  let A := rightVertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ g)
  let B := rightVertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ g)
  let T := replacementClassObj (pullback p g)
  let k := kanReplacementUnit.app (pullback p g)
  let f := s ≫ edgeSectionEvaluation p g 1
  let j₀ := edgeVertexFiberInclusion p g 0
  let j₁ := edgeVertexFiberInclusion p g 1
  rw [reverseEdgeTransport_eq_of_terminalSection p hp g s hs]
  change classOf (X := A) (Y := B) f ≫ classOf (X := B) (Y := T) (j₁ ≫ k) =
    classOf (X := A) (Y := T) (j₀ ≫ k)
  exact (classOf_comp (X := A) (Y := B) (Z := T) f (j₁ ≫ k)).symm.trans <|
    (congrArg (classOf (X := A) (Y := T)) (Category.assoc f j₁ k).symm).trans
      ((classOf_eq_iff_homotopy _ _).2 (homotopy_postcomp H k))

/-- The localized initial fiber inclusion is an isomorphism. -/
theorem isIso_localizedEdgeVertexInclusion_initial {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    IsIso (localizedEdgeVertexInclusion p hp g 1) := by
  let A := rightVertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ g)
  let C := replacementClassObj A.obj
  let : A.obj.KanComplex := A.isKan
  have h : IsIso (classOf (X := A) (Y := C) (kanReplacementUnit.app A.obj)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_kanReplacementUnit A.obj)
  have hj : IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion p g 1)) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _
        (leftAnodyneExtensions_edgeVertexFiberInclusion_initial p hp g))
  rw [localizedEdgeVertexInclusion_eq_map]
  exact @IsIso.comp_isIso _ _ A C _ (classOf (kanReplacementUnit.app A.obj))
    (toKanHomotopyCategory.map (edgeVertexFiberInclusion p g 1)) h hj

/-- Reverse transport is the localized terminal inclusion followed by the inverse
of the localized initial inclusion. -/
theorem reverseEdgeTransport_eq_localized_terminal_comp_inv_initial {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    let := isIso_localizedEdgeVertexInclusion_initial p hp g
    reverseEdgeTransport p hp g =
      localizedEdgeVertexInclusion p hp g 0 ≫ inv (localizedEdgeVertexInclusion p hp g 1) := by
  let := isIso_localizedEdgeVertexInclusion_initial p hp g
  apply (cancel_mono (localizedEdgeVertexInclusion p hp g 1)).1
  simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using
    reverseEdgeTransport_localized_triangle p hp g

/-- Terminal inclusion is invertible exactly when reverse transport is invertible. -/
theorem isIso_localizedEdgeVertexInclusion_terminal_iff {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    IsIso (localizedEdgeVertexInclusion p hp g 0) ↔ IsIso (reverseEdgeTransport p hp g) := by
  let := isIso_localizedEdgeVertexInclusion_initial p hp g
  rw [← reverseEdgeTransport_localized_triangle p hp g]
  exact isIso_comp_right_iff _ _

end KanHomotopyCategory
end LeanFormalizations.Quasicategories
