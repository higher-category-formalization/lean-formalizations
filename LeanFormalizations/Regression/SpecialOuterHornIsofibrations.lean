module

import LeanFormalizations.Quasicategories.SpecialOuterHornIsofibrations

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Regression for RV 1.1.18

The generic higher-dimensional checks retain the actual distinguished edge
and square. The two one-dimensional checks lift the nonconstant forward
walking isomorphism over a product projection with specified endpoints,
using two different fiber vertices.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.SpecialOuterHornIsofibrationsTests

open SSet Quasicategories

section Higher

variable {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y)
    (hq : quasicategoryIsofibrations q) (n : ℕ)

example {a : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X}
    {b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Y}
    (sq : CommSq a (horn (0 + n + 2) 0).ι q b)
    (ha : Nonempty (Edge.mk' (yonedaEquiv (firstOuterHornInitialEdge n ≫ a))).InvStruct) :
    sq.HasLift := hasLift_isofibration_firstOuterHorn_of_invStruct q hq n sq ha

example {a : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X}
    {b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Y}
    (sq : CommSq a (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι q b)
    (ha : Nonempty (Edge.mk' (yonedaEquiv (lastOuterHornFinalEdge n ≫ a))).InvStruct) :
    sq.HasLift := hasLift_isofibration_lastOuterHorn_of_invStruct q hq n sq ha

end Higher

noncomputable section

private abbrev Y : SSet.{0} := coherentIso
private abbrev P : SSet.{0} := nerve (Fin 2)
private abbrev X : SSet.{0} := Y ⨯ P
private abbrev q : X ⟶ Y := prod.fst
private abbrev d (k : Fin 2) : Y ⟶ X :=
  prod.lift (𝟙 Y) (SSet.const (nerveEquiv.symm k))
private abbrev baseEdge : (Δ[1] : SSet.{0}) ⟶ Y :=
  yonedaEquiv.symm coherentIso.hom.edge
private abbrev hornMap (i k : Fin 2) : (Λ[1, i] : SSet.{0}) ⟶ X :=
  (horn 1 i).ι ≫ baseEdge ≫ d k

/-- The prescribed base edge has distinct source and target. -/
private theorem baseEdge_moving :
    Y.δ (1 : Fin 2) (yonedaEquiv baseEdge) ≠
      Y.δ (0 : Fin 2) (yonedaEquiv baseEdge) := by
  have h : yonedaEquiv baseEdge = coherentIso.hom.edge := Equiv.apply_symm_apply _ _
  rw [h, coherentIso.hom.src_eq, coherentIso.hom.tgt_eq]
  intro he
  exact (by decide : false ≠ true) (congrArg (fun x : ComposableArrows WalkingIso.{0} 0 ↦
    WalkingIso.equivBool (x.obj 0)) he)

/-- The actual ambient lift over the forward edge, with either endpoint and
either selected fiber vertex prescribed. -/
private theorem movingLift (i k : Fin 2) :
    (Y.δ (1 : Fin 2) (yonedaEquiv baseEdge) ≠
      Y.δ (0 : Fin 2) (yonedaEquiv baseEdge)) ∧
      ∃ l : (Δ[1] : SSet.{0}) ⟶ X,
        (horn 1 i).ι ≫ l = hornMap i k ∧ l ≫ q = baseEdge ∧
          Nonempty (Edge.mk' (yonedaEquiv l)).InvStruct := by
  have hq : quasicategoryIsofibrations q :=
    quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' Y P).flip
      (quasicategoryIsofibrations_terminal_from P)
  have hSection : d k ≫ q = 𝟙 Y := prod.lift_fst _ _
  have hb : Nonempty (Edge.mk' (yonedaEquiv baseEdge)).InvStruct :=
    ⟨coherentIso.invStructHom.ofEq ((Equiv.apply_symm_apply _ _).symm)⟩
  let sq : CommSq (hornMap i k) (horn 1 i).ι q baseEdge := ⟨by
    calc
      hornMap i k ≫ q = (horn 1 i).ι ≫ (baseEdge ≫ d k) ≫ q :=
        Category.assoc _ _ _
      _ = (horn 1 i).ι ≫ baseEdge ≫ (d k ≫ q) :=
        congrArg ((horn 1 i).ι ≫ ·) (Category.assoc _ _ _)
      _ = (horn 1 i).ι ≫ baseEdge :=
        congrArg ((horn 1 i).ι ≫ ·)
          ((congrArg (baseEdge ≫ ·) hSection).trans (Category.comp_id baseEdge))⟩
  exact ⟨baseEdge_moving, exists_isofibration_oneHornLift_of_invStruct q hq i sq hb⟩

-- Lift from the source of the nonidentity equivalence at the first fiber vertex.
example :
    (Y.δ (1 : Fin 2) (yonedaEquiv baseEdge) ≠
      Y.δ (0 : Fin 2) (yonedaEquiv baseEdge)) ∧
      ∃ l : (Δ[1] : SSet.{0}) ⟶ X,
        (horn 1 (0 : Fin 2)).ι ≫ l = hornMap 0 0 ∧ l ≫ q = baseEdge ∧
          Nonempty (Edge.mk' (yonedaEquiv l)).InvStruct := movingLift 0 0

-- Lift from the target of the same equivalence at a different fiber vertex.
example :
    (Y.δ (1 : Fin 2) (yonedaEquiv baseEdge) ≠
      Y.δ (0 : Fin 2) (yonedaEquiv baseEdge)) ∧
      ∃ l : (Δ[1] : SSet.{0}) ⟶ X,
        (horn 1 (1 : Fin 2)).ι ≫ l = hornMap 1 1 ∧ l ≫ q = baseEdge ∧
          Nonempty (Edge.mk' (yonedaEquiv l)).InvStruct := movingLift 1 1

#print axioms baseEdge_moving
#print axioms movingLift

end

end LeanFormalizations.SpecialOuterHornIsofibrationsTests
