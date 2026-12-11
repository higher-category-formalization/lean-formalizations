module

public import LeanFormalizations.Quasicategories.CartesianKanFiberCriterion
public import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
public import LeanFormalizations.Quasicategories.OppositeCoconeFibers

/-!
# The cocartesian Kan-fiber criterion

The opposite of a cocartesian fibration is Cartesian. The actual
opposite strict vertex fiber is isomorphic to the strict fiber over
the opposite vertex, with its two projection formulas already
available. Transporting the Kan-fiber hypothesis through that
isomorphism gives the left-fibration criterion over an arbitrary base.

This is the dual of HTT Proposition 2.4.2.4.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

private theorem kanFibers_opposite {X Y : SSet.{u}} (q : X ⟶ Y)
    (h : ∀ y : (Δ[0] : SSet.{u}) ⟶ Y, (pullback q y).KanComplex)
    (y : (Δ[0] : SSet.{u}) ⟶ Y.op) :
    (pullback (SSet.opFunctor.map q) y).KanComplex := by
  let x := SSet.opObjEquiv (SSet.yonedaEquiv y)
  have hy : (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ Y.op) = y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact SSet.opObjEquiv.symm_apply_apply _
  let e := oppositeVertexFiberIso q x
  let : (pullback q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Y)).KanComplex := h _
  let : Fibration e.inv := (HomotopicalAlgebra.fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  rw [← hy]
  exact isFibrant_of_fibration e.inv

/-- A map of simplicial sets is a left fibration exactly when it is
cocartesian and its actual strict vertex fibers are Kan complexes. -/
theorem leftFibrations_iff_cocartesianFibrations_and_kanFibers {X Y : SSet.{u}} (q : X ⟶ Y) :
    leftFibrations q ↔ cocartesianFibrations q ∧
      ∀ y : (Δ[0] : SSet.{u}) ⟶ Y, (pullback q y).KanComplex := by
  constructor
  · intro h
    let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
    exact ⟨cocartesianFibrations_of_leftFibrations q h, kanComplex_pullback_of_leftFibrations q h⟩
  · rintro ⟨hq, hKan⟩
    apply (leftFibrations_iff_op_rightFibrations q).2
    exact rightFibrations_of_cartesianFibrations_of_kanFibers _
      ((cocartesianFibrations_iff_op_cartesianFibrations q).1 hq) (kanFibers_opposite q hKan)

end LeanFormalizations.Quasicategories
