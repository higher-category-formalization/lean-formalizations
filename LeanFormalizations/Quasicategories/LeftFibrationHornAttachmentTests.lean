module

import LeanFormalizations.Quasicategories.LeftFibrationHornAttachment
import LeanFormalizations.Quasicategories.Isofibrations

/-! Regression tests for left-fibration gluing with a nonmonic attaching map. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev A : SSet.{0} := Λ[2, 1]
private abbrev B : SSet.{0} := Δ[2]
private abbrev C : SSet.{0} := Δ[0]
private abbrev K : SSet.{0} := coherentIso

private abbrev attach : A ⟶ C := SSet.const (stdSimplex.obj₀Equiv.symm 0)
private abbrev hornInclusion : A ⟶ B := Λ[2, 1].ι

-- The attaching map identifies distinct vertices of the horn.
example : ¬ Mono attach := by
  intro h
  let v₀ : A _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, by simp⟩
  let v₂ : A _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 2, by simp⟩
  have hv : v₀ = v₂ := (injective_of_mono (attach.app (op ⦋0⦌))) rfl
  exact (by decide : (0 : Fin 3) ≠ 2)
    (stdSimplex.obj₀Equiv.symm.injective (congrArg Subtype.val hv))

private theorem leftFibrationProduct (X : SSet.{0}) :
    leftFibrations (prod.fst : X ⨯ K ⟶ X) := by
  apply leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' X K).flip
  intro _ _ _ hj
  apply coherentIso.rlp_terminal_from
  cases hj
  infer_instance

private noncomputable def matchingIso :
    pullback (prod.fst : C ⨯ K ⟶ C) attach ≅
      pullback (prod.fst : B ⨯ K ⟶ B) hornInclusion :=
  ((IsPullback.of_prod_fst_with_id attach K).flip.isoPullback).symm.trans
    (IsPullback.of_prod_fst_with_id hornInclusion K).flip.isoPullback

private theorem matchingIso_over :
    matchingIso.hom ≫ pullback.snd _ hornInclusion = pullback.snd _ attach := by
  simp only [matchingIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_inv_snd]

-- A fiber of the cap over vertex 0 recovers a simplicial set with an edge
-- between two distinct vertices.
example : ∃ x y : (pullback (prod.fst : B ⨯ K ⟶ B)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : C ⟶ B)) _⦋0⦌,
    x ≠ y ∧ Nonempty (SSet.Edge x y) := by
  let fiberIso := (IsPullback.of_prod_fst_with_id
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : C ⟶ B) K).flip.isoPullback
  let inclusion : K ⟶ C ⨯ K := prod.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  let : Mono inclusion := mono_of_mono_fac (prod.lift_snd _ _)
  let intoFiber := inclusion ≫ fiberIso.hom
  let : Mono intoFiber := inferInstanceAs (Mono (inclusion ≫ fiberIso.hom))
  refine ⟨_, _, ?_, ⟨coherentIso.hom.map intoFiber⟩⟩
  intro hv
  have h := (injective_of_mono (intoFiber.app (op ⦋0⦌))) hv
  exact (by decide : false ≠ true) (congrArg (fun (z : K _⦋0⦌) ↦ (z.obj 0).as.down) h)

-- The actual gluings are cartesian over both arms. The first iso explicitly
-- recovers the old total space, with its original projection to the old base.
example : ∃ r : pushout (pullback.fst (prod.fst : C ⨯ K ⟶ C) attach)
      (matchingIso.hom ≫ pullback.fst (prod.fst : B ⨯ K ⟶ B) hornInclusion) ⟶
      pushout attach hornInclusion,
    leftFibrations r ∧
      IsPullback (pushout.inr _ _) (prod.fst : B ⨯ K ⟶ B) r (pushout.inr _ _) ∧
      ∃ h : C ⨯ K ≅ pullback r (pushout.inl _ _),
        h.hom ≫ pullback.fst _ _ = pushout.inl _ _ ∧
        h.hom ≫ pullback.snd _ _ = prod.fst := by
  obtain ⟨r, hr, hc, hb⟩ := leftFibrations_glue_pushout (IsPushout.of_hasPushout attach hornInclusion)
    (leftFibrationProduct C) (leftFibrationProduct B) matchingIso matchingIso_over
  exact ⟨r, hr, hb, hc.isoPullback, hc.isoPullback_hom_fst, hc.isoPullback_hom_snd⟩
