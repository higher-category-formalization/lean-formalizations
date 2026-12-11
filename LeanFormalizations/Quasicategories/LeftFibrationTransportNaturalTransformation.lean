module

public import LeanFormalizations.Quasicategories.LeftFibrationTransportFunctor
public import LeanFormalizations.Quasicategories.EdgeTransportNaturality

/-!
# Natural transformations of transport functors

A map between left fibrations over the same simplicial set gives a map on
each strict Kan vertex fiber. The edge naturality relation extends to the
whole homotopy category of the base. Identity and composition of the given
maps are preserved as identity and vertical composition of the resulting
natural transformations.

[HTT transport construction](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L109-L134)
-/

public section

open CategoryTheory MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.KanHomotopyCategory

open SSet

/-- A map of left fibrations over the same base gives a natural transformation
of transport functors, with the induced map on each actual vertex fiber. -/
@[expose]
noncomputable def leftFibrationTransportNatTrans {X X' Y : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) (q : X' ⟶ Y) (hq : leftFibrations q)
    (f : X ⟶ X') (hf : f ≫ q = p) :
    leftFibrationTransportFunctor p hp ⟶ leftFibrationTransportFunctor q hq :=
  SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun x ↦ vertexFiberClass p hp q hq f hf x) (by
      intro x y e
      change (leftFibrationTransportFunctor p hp).map (SSet.HomotopyCategory.homMk (Edge.ofTruncated e)) ≫
          vertexFiberClass p hp q hq f hf y =
        vertexFiberClass p hp q hq f hf x ≫
          (leftFibrationTransportFunctor q hq).map (SSet.HomotopyCategory.homMk (Edge.ofTruncated e))
      rw [leftFibrationTransportFunctor_map_homMk, leftFibrationTransportFunctor_map_homMk]
      exact transportOnEdge_natural p hp q hq f hf (Edge.ofTruncated e))

/-- The component of the natural transformation is the homotopy class of the
actual map on the Kan vertex pullback. -/
@[simp]
theorem leftFibrationTransportNatTrans_app_mk {X X' Y : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) (q : X' ⟶ Y) (hq : leftFibrations q)
    (f : X ⟶ X') (hf : f ≫ q = p) (x : Y _⦋0⦌) :
    (leftFibrationTransportNatTrans p hp q hq f hf).app (SSet.HomotopyCategory.mk x) =
      vertexFiberClass p hp q hq f hf x := rfl

/-- Identity maps over the base induce identity natural transformations. -/
@[simp]
theorem leftFibrationTransportNatTrans_id {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) :
    leftFibrationTransportNatTrans p hp p hp (𝟙 X) (Category.id_comp p) =
      𝟙 (leftFibrationTransportFunctor p hp) := by
  ext x
  induction x using SSet.HomotopyCategory.rec with
  | mk x =>
    rw [leftFibrationTransportNatTrans_app_mk, NatTrans.id_app]
    change classOf (vertexFiberMap p p (𝟙 X) (Category.id_comp p) (SSet.yonedaEquiv.symm x)) =
      𝟙 (vertexFiber p hp (SSet.yonedaEquiv.symm x))
    rw [vertexFiberMap_id]
    exact classOf_id _

/-- Composition of maps over the base induces vertical composition of the
corresponding transport natural transformations. -/
theorem leftFibrationTransportNatTrans_comp {X X' X'' Y : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) (q : X' ⟶ Y) (hq : leftFibrations q)
    (r : X'' ⟶ Y) (hr : leftFibrations r)
    (f : X ⟶ X') (g : X' ⟶ X'') (hf : f ≫ q = p) (hg : g ≫ r = q) :
    leftFibrationTransportNatTrans p hp q hq f hf ≫ leftFibrationTransportNatTrans q hq r hr g hg =
      leftFibrationTransportNatTrans p hp r hr (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  ext x
  induction x using SSet.HomotopyCategory.rec with
  | mk x =>
    rw [NatTrans.comp_app, leftFibrationTransportNatTrans_app_mk,
      leftFibrationTransportNatTrans_app_mk, leftFibrationTransportNatTrans_app_mk]
    let v := SSet.yonedaEquiv.symm x
    let A := vertexFiber p hp v
    let B := vertexFiber q hq v
    let C := vertexFiber r hr v
    exact (classOf_comp (X := A) (Y := B) (Z := C)
      (vertexFiberMap p q f hf v) (vertexFiberMap q r g hg v)).symm.trans
      (congrArg (classOf (X := A) (Y := C)) (vertexFiberMap_comp p q r f g hf hg v))

end LeanFormalizations.Quasicategories.KanHomotopyCategory
