module

import LeanFormalizations.Quasicategories.EdgeTransportPathComparison
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.KanHomotopyCategory.PathRegression

open SSet

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev J := coherentIso.{0}
private abbrev X := I ⊗ J
private abbrev p := fst I J
private abbrev x := I.δ (1 : Fin 2) (SSet.yonedaEquiv (𝟙 I))
private abbrev y := I.δ (0 : Fin 2) (SSet.yonedaEquiv (𝟙 I))
private abbrev e : Edge x y := Edge.mk' (SSet.yonedaEquiv (𝟙 I))
private abbrev g := SSet.yonedaEquiv.symm e.edge
private abbrev A := pullback p (SSet.yonedaEquiv.symm x)

private theorem hp : leftFibrations p := by
  rintro _ _ _ ⟨i, _⟩
  exact coherentIso.rlp_cylinder_fst I _ inferInstance

-- Change all coefficients to the second object in the walking isomorphism.
private def f : X ⟶ X := lift p (SSet.const coherentIso.x₁)
private theorem hf : f ≫ p = p := CartesianMonoidalCategory.lift_fst _ _

private def label : A ⟶ J := pullback.fst p (SSet.yonedaEquiv.symm x) ≫ snd I J

-- At the initial vertex take the input label. At the final vertex move to x₀.
private def moving : I ⊗ A ⟶ J :=
  (coherentIso.homEquivVertices _).symm fun z ↦
    if stdSimplex.obj₀Equiv z.1 = 0 then (label.app _ z.2).obj 0 else WalkingIso.zero

private def s : A ⟶ sectionSpace p g :=
  (sectionSpaceHomEquiv p g A).symm
    ⟨lift (fst I A ≫ g) moving, CartesianMonoidalCategory.lift_fst _ _⟩

private theorem app (i : Fin 2) :
    s ≫ edgeSectionEvaluation p g i ≫ pullback.fst p (stdSimplex.δ i ≫ g) ≫ snd I J =
      if i = 1 then label else SSet.const coherentIso.x₀ := by
  rw [← Category.assoc _ (pullback.fst _ _) _, ← Category.assoc s,
    edgeSectionEvaluation_fst_eq_family]
  unfold s
  rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd]
  apply (coherentIso.homEquivVertices _).injective
  funext z
  rw [coherentIso.homEquivVertices_comp_apply, coherentIso.homEquivVertices_comp_apply]
  unfold moving
  erw [Equiv.apply_symm_apply]
  fin_cases i
  · rfl
  · rfl

private theorem hs : s ≫ edgeSourceEvaluation p e = 𝟙 A := by
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · change (s ≫ edgeSourceEvaluation p e) ≫ pullback.fst p (SSet.yonedaEquiv.symm x) ≫ p =
        (𝟙 A ≫ pullback.fst p (SSet.yonedaEquiv.symm x)) ≫ p
      rw [Category.id_comp, pullback.condition, ← Category.assoc]
      exact congrArg (fun a : A ⟶ Δ[0] ↦ a ≫ SSet.yonedaEquiv.symm x)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · change s ≫ edgeSourceEvaluation p e ≫ pullback.fst p (SSet.yonedaEquiv.symm x) ≫ snd I J =
        (𝟙 A ≫ pullback.fst p (SSet.yonedaEquiv.symm x)) ≫ snd I J
      rw [Category.id_comp, ← Category.assoc (edgeSourceEvaluation p e), edgeSourceEvaluation_fst]
      unfold edgeSectionEvaluationToTotal
      rw [Category.assoc (edgeSectionEvaluation _ _ _)]
      exact app 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem endpoint :
    s ≫ edgeTargetEvaluation p e ≫ pullback.fst p (SSet.yonedaEquiv.symm y) ≫ snd I J =
      SSet.const coherentIso.x₀ := by
  rw [← Category.assoc (edgeTargetEvaluation _ _), edgeTargetEvaluation_fst]
  unfold edgeSectionEvaluationToTotal
  rw [Category.assoc (edgeSectionEvaluation _ _ _)]
  exact app 0

private abbrev b := vertexFiberMap p p f hf (SSet.yonedaEquiv.symm x)
private abbrev c := vertexFiberMap p p f hf (SSet.yonedaEquiv.symm y)
private abbrev m := sectionSpacePostcompose p p f hf g

-- The input label genuinely varies over the whole coherent interval.
private def input : J ⟶ A :=
  pullback.lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 J))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
      rw [show SSet.yonedaEquiv.symm x = stdSimplex.δ (1 : Fin 2) by
        rw [← edgeMap_source e]
        simp [e]]
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
      exact CartesianMonoidalCategory.lift_fst _ _)

example : input ≫ label = 𝟙 J := by
  rw [label, ← Category.assoc, input, pullback.lift_fst, CartesianMonoidalCategory.lift_snd]

private theorem distinct :
    b ≫ s ≫ edgeTargetEvaluation p e ≠ (s ≫ edgeTargetEvaluation p e) ≫ c := by
  intro eq
  have h := congrArg (fun k ↦ input ≫ k ≫ pullback.fst p (SSet.yonedaEquiv.symm y) ≫ snd I J) eq
  simp only [Category.assoc, endpoint, c, vertexFiberMap, pullback.lift_fst_assoc,
    f, CartesianMonoidalCategory.lift_snd, SSet.comp_const] at h
  have v := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) coherentIso.x₀
  exact Bool.false_ne_true (congrArg (fun z : J _⦋0⦌ ↦ WalkingIso.equivBool (z.obj 0)) v)

-- Instantiate the source contraction and compare it with a separately constructed
-- lift path over the same input. The discrepancy survives evaluation on the target.
example : ∃ H : A ⊗ J ⟶ sectionSpace p g,
    (lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H) ≫ edgeTargetEvaluation p e ≠
      (lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H) ≫ edgeTargetEvaluation p e ∧
    H ≫ edgeSourceEvaluation p e = fst A J ≫ b ∧
    ∃ (K : A ⊗ J ⟶ sectionSpace p g)
      (L : LiftPath (edgeSourceEvaluation p e) (fst A J ≫ b) H K),
      (lift (𝟙 A) (SSet.const coherentIso.x₀) ▷ J) ≫ L.hom = fst A J ≫ b ≫ s ∧
      (lift (𝟙 A) (SSet.const coherentIso.x₁) ▷ J) ≫ L.hom = fst A J ≫ s ≫ m := by
  obtain ⟨C⟩ := exists_edgeLiftContraction p hp e s hs
  let H := edgeTransportLiftPath p p f hf e s s hs C
  have h₀ : (b ≫ s) ≫ edgeSourceEvaluation p e = b := by rw [Category.assoc, hs, Category.comp_id]
  have h₁ : (s ≫ m) ≫ edgeSourceEvaluation p e = b := by
    unfold m b
    rw [Category.assoc, sectionSpacePostcompose_edgeSourceEvaluation,
      ← Category.assoc, hs, Category.id_comp]
  obtain ⟨k, hk₀, hk₁, hkb⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (edgeSourceEvaluation_lifts_monos p hp e) h₀ h₁
  let K : LiftPath (edgeSourceEvaluation p e) b (b ≫ s) (s ≫ m) := ⟨k, hk₀, hk₁, hkb⟩
  obtain ⟨L, hL, hR⟩ := edgeTransportLiftPath_relative p p f hf e s s hp hs C K
  refine ⟨H.hom, ?_, H.over, K.hom, L, hL, hR⟩
  obtain ⟨a, d⟩ := edgeTransportLiftPath_target p p f hf e s s hs C
  intro ht
  apply distinct
  rw [Category.assoc, Category.assoc] at ht
  exact a.symm.trans (ht.trans d)
#print axioms LiftPath.relative
#print axioms edgeSourceEvaluation_lifts_monos
#print axioms exists_edgeLiftContraction
#print axioms edgeTransportLiftPath
#print axioms edgeTransportLiftPath_target
#print axioms edgeTransportLiftPath_relative

end

end LeanFormalizations.Quasicategories.KanHomotopyCategory.PathRegression
