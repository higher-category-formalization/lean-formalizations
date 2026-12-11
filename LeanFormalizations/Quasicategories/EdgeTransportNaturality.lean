module

public import LeanFormalizations.Quasicategories.EdgeTransportComposition
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition

/-!
# Naturality of edge transport

A map over a fixed base of two left fibrations induces maps of the strict
Kan vertex fibers. Reindexing a source section and postcomposing a source
section agree after source evaluation. The coherent comparison of these
lifts restricts to an ordinary homotopy between the two resulting maps to
the target fiber, proving the transport square in the homotopy category.

[HTT transport construction](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L109-L134)
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.KanHomotopyCategory

open SSet

private theorem vertexFiberMap_rebase {X X' Y : SSet.{u}} (p : X ⟶ Y) (q : X' ⟶ Y)
    (f : X ⟶ X') (hf : f ≫ q = p) {v w : (Δ[0] : SSet.{u}) ⟶ Y} (h : v = w) :
    vertexFiberMap p q f hf v ≫ eqToHom (congrArg (fun a : Δ[0] ⟶ Y ↦ pullback q a) h) =
      eqToHom (congrArg (fun a : Δ[0] ⟶ Y ↦ pullback p a) h) ≫ vertexFiberMap p q f hf w := by
  subst w
  simp

/-- Postcomposition of sections commutes with evaluation in the named source fiber. -/
theorem sectionSpacePostcompose_edgeSourceEvaluation {X X' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (f : X ⟶ X') (hf : f ≫ q = p)
    {x y : Y _⦋0⦌} (e : Edge x y) :
    sectionSpacePostcompose p q f hf (SSet.yonedaEquiv.symm e.edge) ≫ edgeSourceEvaluation q e =
      edgeSourceEvaluation p e ≫ vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x) := by
  unfold edgeSourceEvaluation
  rw [← Category.assoc, sectionSpacePostcompose_edgeSectionEvaluation, Category.assoc,
    vertexFiberMap_rebase p q f hf (edgeMap_source e), Category.assoc]

/-- Postcomposition of sections commutes with evaluation in the named target fiber. -/
theorem sectionSpacePostcompose_edgeTargetEvaluation {X X' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (f : X ⟶ X') (hf : f ≫ q = p)
    {x y : Y _⦋0⦌} (e : Edge x y) :
    sectionSpacePostcompose p q f hf (SSet.yonedaEquiv.symm e.edge) ≫ edgeTargetEvaluation q e =
      edgeTargetEvaluation p e ≫ vertexFiberMap p q f hf (SSet.yonedaEquiv.symm y) := by
  unfold edgeTargetEvaluation
  rw [← Category.assoc, sectionSpacePostcompose_edgeSectionEvaluation, Category.assoc,
    vertexFiberMap_rebase p q f hf (edgeMap_target e), Category.assoc]

private theorem rlp_monomorphisms_edgeSourceEvaluation {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) {x y : Y _⦋0⦌} (e : Edge x y) :
    (monomorphisms SSet.{u}).rlp (edgeSourceEvaluation p e) := by
  unfold edgeSourceEvaluation
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _
    (rlp_monomorphisms_edgeSectionEvaluation_source p hp (SSet.yonedaEquiv.symm e.edge))
    (rlp_of_isIso _ _)

/-- The homotopy class of the induced map between strict Kan vertex fibers. -/
@[expose]
noncomputable def vertexFiberClass {X X' Y : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) (q : X' ⟶ Y) (hq : leftFibrations q)
    (f : X ⟶ X') (hf : f ≫ q = p) (x : Y _⦋0⦌) :
    vertexFiber p hp (SSet.yonedaEquiv.symm x) ⟶
      vertexFiber q hq (SSet.yonedaEquiv.symm x) :=
  classOf (vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x))

/-- A map of two left fibrations over the same simplicial set commutes with
edge transport in the homotopy category. -/
theorem transportOnEdge_natural {X X' Y : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) (q : X' ⟶ Y) (hq : leftFibrations q)
    (f : X ⟶ X') (hf : f ≫ q = p) {x y : Y _⦋0⦌} (e : Edge x y) :
    transportOnEdge p hp e ≫ vertexFiberClass p hp q hq f hf y =
      vertexFiberClass p hp q hq f hf x ≫ transportOnEdge q hq e := by
  let g : Δ[1] ⟶ Y := SSet.yonedaEquiv.symm e.edge
  let m := sectionSpacePostcompose p q f hf g
  let fx := vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x)
  let fy := vertexFiberMap p q f hf (SSet.yonedaEquiv.symm y)
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSourceEvaluation p hp e)
  obtain ⟨t, _, ht, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSourceEvaluation q hq e)
  have hfm : (s ≫ m) ≫ edgeSourceEvaluation q e = fx := by
    change (s ≫ sectionSpacePostcompose p q f hf g) ≫ edgeSourceEvaluation q e = fx
    rw [Category.assoc, sectionSpacePostcompose_edgeSourceEvaluation,
      ← Category.assoc, hs, Category.id_comp]
  have hft : (fx ≫ t) ≫ edgeSourceEvaluation q e = fx := by
    rw [Category.assoc, ht, Category.comp_id]
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSourceEvaluation q hq e) hfm hft
  have e₀ : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ (H ≫ edgeTargetEvaluation q e) =
      (s ≫ edgeTargetEvaluation p e) ≫ fy := by
    rw [← Category.assoc, h₀, Category.assoc,
      show m ≫ edgeTargetEvaluation q e = edgeTargetEvaluation p e ≫ fy from
        sectionSpacePostcompose_edgeTargetEvaluation p q f hf e, ← Category.assoc]
  have e₁ : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ (H ≫ edgeTargetEvaluation q e) =
      fx ≫ (t ≫ edgeTargetEvaluation q e) := by
    rw [← Category.assoc, h₁, Category.assoc]
  rw [← transportOnEdge_eq_of_sourceSection p hp e s hs,
    ← transportOnEdge_eq_of_sourceSection q hq e t ht]
  let A := vertexFiber p hp (SSet.yonedaEquiv.symm x)
  let B := vertexFiber p hp (SSet.yonedaEquiv.symm y)
  let C := vertexFiber q hq (SSet.yonedaEquiv.symm x)
  let D := vertexFiber q hq (SSet.yonedaEquiv.symm y)
  have hH : Nonempty (SSet.Homotopy ((s ≫ edgeTargetEvaluation p e) ≫ fy)
      (fx ≫ (t ≫ edgeTargetEvaluation q e))) :=
    ⟨homotopyOfCoherentCylinder (H ≫ edgeTargetEvaluation q e) e₀ e₁⟩
  exact (classOf_comp (X := A) (Y := B) (Z := D) _ _).symm.trans
    (((classOf_eq_iff_homotopy (X := A) (Y := D) _ _).2 hH).trans
      (classOf_comp (X := A) (Y := C) (Z := D) _ _))

end LeanFormalizations.Quasicategories.KanHomotopyCategory
