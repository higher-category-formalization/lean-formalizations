module

import LeanFormalizations.Quasicategories.KanGeneratorSquare
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.KanGeneratorSquareTests

open KanGeneratorSquare
noncomputable section

private abbrev T := ⊤_ SSet.{0}
private abbrev J := coherentIso.{0}
private abbrev p : T ⟶ J := SSet.const coherentIso.x₀
private abbrev v : J ⟶ T := terminal.from _
private abbrev w : CommSq p (𝟙 T) v (𝟙 T) := ⟨terminal.hom_ext _ _⟩
private abbrev A := (Δ[0] : SSet.{0})
private abbrev B := (Δ[1] : SSet.{0})
private abbrev i : A ⟶ B := stdSimplex.δ 1
private abbrev edge : B ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge

private instance : Fibration v := (modelCategoryQuillen.fibration_iff _).2
  (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)
private instance : J.KanComplex := (isFibrant_iff J).2 (inferInstance : Fibration v)
private instance : T.KanComplex := by
  apply (isFibrant_iff _).2
  rw [show terminal.from T = 𝟙 T from terminal.hom_ext _ _]
  infer_instance

private theorem distinct : coherentIso.x₀.{0} ≠ coherentIso.x₁ :=
  fun e ↦ Bool.false_ne_true (congrArg (fun z ↦ (z.obj 0).as.down) e)

private theorem good : HasSimplicialHomotopyInverse (inputGap w) := by
  let P := pullback v (𝟙 T)
  let := kanFibration_pullback_snd v (𝟙 T)
  let : P.KanComplex := isFibrant_of_fibration (pullback.snd v (𝟙 T))
  apply homotopyInverse_of_terminal_comparison
  · apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [show terminal.from T = 𝟙 T from terminal.hom_ext _ _]
    exact rlp_of_isIso _ _
  · apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [show terminal.from P = pullback.fst v (𝟙 T) ≫ v from terminal.hom_ext _ _]
    exact (monomorphisms SSet).rlp.comp_mem _ _ (rlp_of_isIso _ _) coherentIso.rlp_terminal_from

private theorem not_fibration_of_missed {E R K : SSet.{0}} [E.KanComplex] (f : E ⟶ R)
    (h : HasSimplicialHomotopyInverse f) (b : K ⟶ R) (miss : ∀ a : K ⟶ E, a ≫ f ≠ b) :
    ¬ Fibration f := by
  intro hf
  obtain ⟨g, ⟨s⟩, ⟨t⟩⟩ := h
  have lifts := rlp_monomorphisms_of_fibration_of_homotopyInverse f g s t
  let bot : K.Subcomplex := ⊥
  let sq : CommSq (Subcomplex.isInitialBot.to E) bot.ι f b := ⟨Subsingleton.elim _ _⟩
  let := lifts bot.ι (monomorphisms.infer_property bot.ι)
  exact miss sq.lift sq.fac_right

-- The input is Cartesian up to homotopy but cannot be a strict pullback or have a
-- fibrational gap: its Y-coordinate always picks the first of two isomorphic objects.
private theorem input_not_fibration : ¬ Fibration (inputGap w) := by
  let other : A ⟶ pullback v (𝟙 T) := pullback.lift (SSet.const coherentIso.x₁) (terminal.from _) (terminal.hom_ext _ _)
  apply not_fibration_of_missed _ good other
  intro a eq
  have e := congrArg (· ≫ pullback.fst v (𝟙 T)) eq
  simp only [inputGap, other, Category.assoc, pullback.lift_fst, p, SSet.comp_const] at e
  exact distinct (congrArg (fun g : A ⟶ J ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) e)

private theorem edge_left : i ≫ edge = SSet.const coherentIso.x₀ := by
  rw [edge, i, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
private theorem edge_right : stdSimplex.δ (0 : Fin 2) ≫ edge = SSet.const coherentIso.x₁ := by
  rw [edge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]

private abbrev along : 𝟙_ SSet.{0} ⟶ matching i p :=
  pullback.lift (curry' (terminal.from A)) (curry' edge) (by
    rw [curry'_ihom_map, p, SSet.comp_const, ← edge_left, curry', curry', curry_pre_app,
      rightUnitor_naturality_assoc])

-- Put the nonconstant walking-isomorphism edge in the B-coordinate, extending the
-- constant prescription on A. This compatible datum does not come from the point.
private def prescribed : 𝟙_ SSet.{0} ⟶ gapTarget i w :=
  pullback.lift along (curry' (terminal.from B)) (by
    apply pullback.hom_ext
    · exact (IsTerminal.isTerminalObj (ihom A) _ terminalIsTerminal).hom_ext _ _
    · exact (IsTerminal.isTerminalObj (ihom B) _ terminalIsTerminal).hom_ext _ _)

private theorem missed (a : 𝟙_ SSet.{0} ⟶ (ihom B).obj T) : a ≫ outputGap i w ≠ prescribed := by
  intro h
  have he := congrArg (· ≫ pullback.fst (vertical i w) (comparison i (𝟙 T)) ≫
    pullback.snd ((ihom A).map p) ((MonoidalClosed.pre i).app J)) h
  rw [show a = curry' (terminal.from B) from
    (IsTerminal.isTerminalObj (ihom B) _ terminalIsTerminal).hom_ext _ _] at he
  simp only [Category.assoc, outputGap, prescribed, along, pullback.lift_fst_assoc, comparison_snd,
    pullback.lift_snd, curry'_ihom_map, p, SSet.comp_const] at he
  have eq : SSet.const (X := B) coherentIso.x₀ = edge := curry'_injective he
  have ends := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) eq
  rw [edge_right, SSet.comp_const] at ends
  exact distinct (congrArg (fun g : A ⟶ J ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ends)

example : HasSimplicialHomotopyInverse (inputGap w) ∧ ¬ Fibration (inputGap w) ∧
    Fibration (vertical i w) ∧ HasSimplicialHomotopyInverse (outputGap i w) ∧ ¬ Fibration (outputGap i w) := by
  have h := outputGap_inverse i w good
  exact ⟨good, input_not_fibration, vertical_fibration i w, h, not_fibration_of_missed _ h prescribed missed⟩

-- Track both projections when the new matching data are not terminal. Projecting a
-- pair consisting of a constant vertex 1 and the edge 0→1 onto its second sheet
-- gives vertex 0 on the face but retains the entire nonconstant edge on the simplex.
private abbrev pr : J ⊗ J ⟶ J := CartesianMonoidalCategory.snd _ _
private abbrev projSquare : CommSq (𝟙 (J ⊗ J)) pr pr (𝟙 J) := ⟨by simp⟩
private abbrev pairEdge : B ⟶ J ⊗ J := CartesianMonoidalCategory.lift (SSet.const coherentIso.x₁) edge
private abbrev moved := curry' pairEdge ≫ comparison i (𝟙 (J ⊗ J)) ≫ vertical i projSquare

example : moved ≫ pullback.fst _ _ = curry' (SSet.const (X := A) coherentIso.x₀) ∧
    moved ≫ pullback.snd _ _ = curry' edge := by
  have e : moved = curry' edge ≫ comparison i (𝟙 J) := by
    rw [moved, (square i projSquare).w, ← Category.assoc, curry'_ihom_map,
      show pairEdge ≫ pr = edge from CartesianMonoidalCategory.lift_snd ..]
  rw [e, Category.assoc, Category.assoc, comparison_fst, comparison_snd]
  constructor
  · rw [← edge_left, curry', curry', curry_pre_app, rightUnitor_naturality_assoc]
  · rw [(ihom B).map_id, Category.comp_id]

end
end LeanFormalizations.Quasicategories.KanGeneratorSquareTests
