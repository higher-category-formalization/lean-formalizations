module

import LeanFormalizations.Quasicategories.OvercategoryRelativeQuasicategory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Limits
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev I : SSet.{0} := Δ[1]
private abbrev B : SSet.{0} := Δ[2]
private noncomputable abbrev E : SSet.{0} := I ⨯ B

private theorem simplexQuasicategory (n : ℕ) : (Δ[n] : SSet.{0}).Quasicategory := by
  let e := SSet.stdSimplex.isoNerve.{0} n
  constructor
  intro d j f h0 hd
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hd (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

private abbrev lastVertex : (Δ[0] : SSet.{0}) ⟶ I :=
  SSet.stdSimplex.δ (0 : Fin 2)

private abbrev firstVertex : (Δ[0] : SSet.{0}) ⟶ I :=
  SSet.stdSimplex.δ (1 : Fin 2)

private abbrev baseEdge : I ⟶ B := SSet.stdSimplex.δ (0 : Fin 3)

private noncomputable abbrev ambientProjection : E ⟶ B := prod.snd

private noncomputable abbrev liftedEdge : I ⟶ E :=
  prod.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) baseEdge

private theorem ambientProjectionInnerFibration : SSet.InnerFibration ambientProjection := by
  let : I.Quasicategory := simplexQuasicategory 1
  exact ⟨SSet.innerFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' I B)
    ((SSet.quasicategory_iff_innerFibration I).mp inferInstance).mem⟩

-- The two vertices (0,2) and (1,2) both lie over 2, so the ambient
-- fibration cannot reduce to an identity or an isomorphism.
private theorem ambientProjectionNotMono : ¬ Mono ambientProjection := by
  intro h
  let : Mono ambientProjection := h
  let v := lastVertex ≫ baseEdge
  have hPair : prod.lift firstVertex v = prod.lift lastVertex v :=
    (cancel_mono ambientProjection).mp (by simp [ambientProjection])
  have hVertex : firstVertex = lastVertex := by
    simpa using congrArg (fun (a : (Δ[0] : SSet.{0}) ⟶ E) => a ≫ prod.fst) hPair
  have h01 := congrArg (fun a : (Δ[0] : SSet.{0}) ⟶ I =>
    SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv a)) hVertex
  exact (by decide : (0 : Fin 2) ≠ 1) (by
    simpa only [firstVertex, lastVertex, SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using h01)

-- The diagram follows 1 → 2 in the base and is restricted to 2.
-- Check the literal relative target and both distinct comparison legs.
private theorem ambientChangeComparison :
    liftedEdge ≫ ambientProjection = baseEdge ∧
      SSet.Quasicategory (leftJoinExtensions liftedEdge) ∧
      SSet.Quasicategory (pullback
        (leftJoinExtensionsPostcomp (lastVertex ≫ liftedEdge) ambientProjection ≫
          (leftJoinExtensionsAssocIso lastVertex liftedEdge ambientProjection).hom)
        (leftJoinExtensionsRestrict lastVertex (liftedEdge ≫ ambientProjection))) ∧
      rightFibrations
        (leftJoinExtensionsRelativeComparison lastVertex liftedEdge ambientProjection) ∧
      leftJoinExtensionsRelativeComparison lastVertex liftedEdge ambientProjection ≫
          pullback.fst _ _ = leftJoinExtensionsRestrict lastVertex liftedEdge ∧
      leftJoinExtensionsRelativeComparison lastVertex liftedEdge ambientProjection ≫
          pullback.snd _ _ = leftJoinExtensionsPostcomp liftedEdge ambientProjection := by
  let : B.Quasicategory := simplexQuasicategory 2
  let : SSet.InnerFibration ambientProjection := ambientProjectionInnerFibration
  let : E.Quasicategory := SSet.quasicategory_of_innerFibration ambientProjection
  exact ⟨by simp [liftedEdge, ambientProjection], quasicategory_leftJoinExtensions _,
    quasicategory_leftJoinExtensionsRelativeTarget _ _ _,
    rightFibrations_leftJoinExtensionsRelativeComparison _ _ _,
    leftJoinExtensionsRelativeComparison_fst _ _ _,
    leftJoinExtensionsRelativeComparison_snd _ _ _⟩

end LeanFormalizations.Quasicategories
