module

public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.RightHornTerminalPrism
public import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion

/-!
# A fixed-edge evaluation criterion for Kan fibrations

The cotensor comparison of a left fibration is itself left. Its actual
vertex fibers are the vertex fibers of restriction in a fixed-diagram
section space. Triviality can therefore be tested on those restrictions.
At the terminal vertex of an edge, this identifies the condition in the
right homotopy extension criterion with triviality of target evaluation.

[HTT Proposition 2.1.3.1 proof](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L485-L500)
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The actual cotensor comparison of a left fibration is trivial Kan
exactly when every fixed-diagram restriction is trivial Kan. -/
theorem rlp_monomorphisms_internalHomComparison_iff_sectionSpaceRestriction
    {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i] (p : X ⟶ Y) (hp : leftFibrations p)
    (q : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (monomorphisms SSet.{u}).rlp q.π ↔
      ∀ g : B ⟶ Y, (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i p g) := by
  let P := (monomorphisms SSet.{u}).rlp
  refine ⟨?_, ?_⟩
  · intro h g
    obtain ⟨k, _, _, hk⟩ := isPullback_sectionSpaceRestriction i p g q
    exact P.of_isPullback hk h
  intro h
  apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers q.π
    (leftFibrations_internalHomComparison hp q)
  intro v
  let vY : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj Y := v ≫ q.snd
  let g : B ⟶ Y :=
    (functionSpaceVertexEquiv B Y).symm (SSet.yonedaEquiv vY)
  have hg : functionSpaceDiagramPoint g = vY := by
    simp only [functionSpaceDiagramPoint, g, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hPre : functionSpaceDiagramPoint g ≫ (pre i).app Y = functionSpaceDiagramPoint (i ≫ g) := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
      (functionSpaceVertexEquiv_pre i g)
  let a : (Δ[0] : SSet.{u}) ⟶ sectionSpace p (i ≫ g) :=
    pullback.lift (v ≫ q.fst) (𝟙 _) (by
      change (v ≫ q.fst) ≫ (ihom A).map p = 𝟙 _ ≫ functionSpaceDiagramPoint (i ≫ g)
      rw [Category.id_comp, ← hPre]
      rw [hg]
      change (v ≫ q.fst) ≫ (internalHom.obj (op A)).map p =
        (v ≫ q.snd) ≫ (internalHom.map i.op).app Y
      exact (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) q.isPullback.w).trans
        (Category.assoc _ _ _).symm))
  obtain ⟨k, hk₁, hk₂, hk⟩ := isPullback_sectionSpaceRestriction i p g q
  have hav : a ≫ k = v := by
    apply q.hom_ext
    · rw [Category.assoc, hk₁]
      exact pullback.lift_fst _ _ _
    · let s := pullback.snd ((ihom A).map p) (functionSpaceDiagramPoint (i ≫ g))
      have hs : a ≫ s = 𝟙 _ := pullback.lift_snd _ _ _
      have hcongr : a ≫ (k ≫ q.snd) = a ≫ (s ≫ functionSpaceDiagramPoint g) :=
        congrArg (a ≫ ·) hk₂
      have hcal : (a ≫ s) ≫ functionSpaceDiagramPoint g = vY := by
        rw [hs, Category.id_comp, hg]
      exact (Category.assoc _ _ _).trans
        (hcongr.trans ((Category.assoc _ _ _).symm.trans hcal))
  let r := sectionSpaceRestriction i p g
  have hr : P r := h g
  let W := pullback r a
  have hW : P (pullback.snd r a) := P.pullback_snd r a hr
  have ht : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  have hTerm : P (terminal.from W) := by
    rw [terminalIsTerminal.hom_ext (terminal.from W)
      (pullback.snd r a ≫ terminal.from (Δ[0] : SSet.{u}))]
    exact P.comp_mem _ _ hW (rlp_of_isIso _ _)
  have hS := (IsPullback.of_hasPullback r a).flip.paste_vert hk.flip
  rw [hav] at hS
  let e : W ≅ pullback q.π v := hS.flip.isoPullback
  have he : e.inv ≫ terminal.from W = terminal.from (pullback q.π v) :=
    terminalIsTerminal.hom_ext _ _
  rw [← he]
  exact P.comp_mem _ _ (rlp_of_isIso _ _) hTerm

/-- The terminal endpoint comparison of a left fibration is trivial Kan
exactly when all fixed-edge target evaluations are trivial Kan. -/
theorem rlp_monomorphisms_terminalEndpointComparison_iff_edgeSectionEvaluation
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (0 : Fin 2)) p) :
    (monomorphisms SSet.{u}).rlp q.π ↔
      ∀ g : (Δ[1] : SSet.{u}) ⟶ Y,
        (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p g 0) := by
  let i := stdSimplex.δ.{u} (0 : Fin 2)
  let P := (monomorphisms SSet.{u}).rlp
  refine (rlp_monomorphisms_internalHomComparison_iff_sectionSpaceRestriction i p hp q).trans ?_
  constructor
  · intro h g
    exact P.comp_mem _ (pointSectionSpaceIso p (i ≫ g)).hom (h g) (rlp_of_isIso _ _)
  · intro h g
    exact (P.cancel_right_of_respectsIso (sectionSpaceRestriction i p g)
      (pointSectionSpaceIso p (i ≫ g)).hom).1 (h g)

/-- A left fibration is Kan exactly when every fixed-edge target evaluation is trivial Kan. -/
theorem fibration_iff_rlp_monomorphisms_edgeSectionEvaluation_target
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p) :
    Fibration p ↔ ∀ g : (Δ[1] : SSet.{u}) ⟶ Y,
      (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p g 0) := by
  rw [HomotopicalAlgebra.fibration_iff, kanFibrations_eq_left_inf_right]
  let q := Functor.PullbackObjObj.ofHasPullback internalHom (stdSimplex.δ (0 : Fin 2)) p
  let hq := (rightFibrations_iff_terminalEndpointComparison p q).trans
    (rlp_monomorphisms_terminalEndpointComparison_iff_edgeSectionEvaluation p hp q)
  exact ⟨fun h ↦ hq.1 h.2, fun h ↦ ⟨hp, hq.2 h⟩⟩

end LeanFormalizations.Quasicategories
