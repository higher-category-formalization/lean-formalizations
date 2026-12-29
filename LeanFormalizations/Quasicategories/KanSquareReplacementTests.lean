module

import LeanFormalizations.Quasicategories.KanSquareReplacementMoving
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-! The two distinct points of a contractible codiscrete nerve. Their strict pullback is
empty, but the homotopy pullback is not. We also move a resolved gap along a label swap
and read the changed vertex through a projection. -/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet Opposite
open LeanFormalizations.Quasicategories KanSquare
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.KanSquareTests
noncomputable section
set_option backward.isDefEq.respectTransparency false
private abbrev point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev empty : SSet.{0} := (SimplicialObject.const (Type 0)).obj Empty
private abbrev colors := nerve (Codiscrete Bool)
private def pointTerminal : IsTerminal point := Functor.isTerminalConst _ Types.isTerminalPUnit
private instance pointKan : point.KanComplex :=
  (isFibrant_iff_of_isTerminal (pointTerminal.from _) pointTerminal).2 (fibration_of_const _)
private instance emptyKan : empty.KanComplex :=
  (isFibrant_iff_of_isTerminal (pointTerminal.from _) pointTerminal).2 (fibration_of_const _)
private instance colorsKan : colors.KanComplex := by
  apply (isFibrant_iff _).2
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (rlp_terminal_from_nerveCodiscrete Bool))
private abbrev vertex (b : Bool) : colors _⦋0⦌ := ComposableArrows.mk₀ (Codiscrete.mk b)
private abbrev tip (b : Bool) : point ⟶ colors := SSet.const (vertex b)
private abbrev forget : colors ⟶ point := pointTerminal.from _
private theorem forget_he : HE forget := by
  let e := terminalIsTerminal.uniqueUpToIso pointTerminal
  have h : forget = terminal.from colors ≫ e.hom := pointTerminal.hom_ext _ _
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [h]
  exact (monomorphisms SSet.{0}).rlp.comp_mem _ _ (rlp_terminal_from_nerveCodiscrete Bool) (rlp_of_isIso _ e.hom)
private abbrev noneLeg : empty ⟶ point := pointTerminal.from _
private theorem comm : CommSq noneLeg noneLeg (tip false) (tip true) :=
  ⟨by apply SSet.hom_ext; intro n; exact ConcreteCategory.hom_ext _ _ fun z ↦ (show Empty from z).elim⟩

private theorem emptyCone (c : PullbackCone (tip false) (tip true)) (n : SimplexCategoryᵒᵖ) (z : c.pt.obj n) : False := by
  have e := congrArg (fun l : c.pt ⟶ colors ↦ ((l.app n z).obj 0).as) c.condition
  exact Bool.false_ne_true e

private theorem strict : IsPullback noneLeg noneLeg (tip false) (tip true) := by
  apply IsPullback.of_isLimit' comm
  refine PullbackCone.IsLimit.mk comm.w (fun c ↦ { app n := ↾fun z ↦ (emptyCone c n z).elim }) ?_ ?_ ?_
  · intro c; exact pointTerminal.hom_ext _ _
  · intro c; exact pointTerminal.hom_ext _ _
  · intro c m _ _; apply SSet.hom_ext; intro n
    exact ConcreteCategory.hom_ext _ _ fun z ↦ (emptyCone c _ z).elim

private theorem not_hc : ¬ IsHomotopyCartesian noneLeg noneLeg (tip false) (tip true) := by
  intro h
  let sq : CommSq noneLeg noneLeg (𝟙 point) (𝟙 point) := ⟨rfl⟩
  have hh := (moving_iff comm sq (𝟙 _) (𝟙 _) (𝟙 _) forget (pointTerminal.hom_ext _ _)
    (pointTerminal.hom_ext _ _) (pointTerminal.hom_ext _ _) (pointTerminal.hom_ext _ _)
    (he_iso _) (he_iso _) (he_iso _) forget_he).1 h
  obtain ⟨r,_,_⟩ := (iff_fibration sq).1 hh
  let l : point ⟶ pullback (𝟙 point) (𝟙 point) := pullback.lift (𝟙 point) (𝟙 point) rfl
  exact (show Empty from r.app _ (l.app (op ⦋0⦌) PUnit.unit)).elim

-- All four corners are Kan, so it is the missing fibrational leg that matters here.
example : IsPullback noneLeg noneLeg (tip false) (tip true) ∧
    ¬ IsHomotopyCartesian noneLeg noneLeg (tip false) (tip true) := ⟨strict,not_hc⟩

private def nonmonic : Replacement forget := ⟨point,forget,𝟙 _,Category.comp_id _,forget_he,(fibration_iff _).1 inferInstance⟩

-- This replacement entrance identifies two distinct vertices, and so is not anodyne.
example : ¬ Mono nonmonic.i := by
  intro h
  have eq := (cancel_mono nonmonic.i).1 (pointTerminal.hom_ext (tip false ≫ nonmonic.i) (tip true ≫ nonmonic.i))
  exact Bool.false_ne_true (congrArg (fun k : point ⟶ colors ↦ ((k.app (op ⦋0⦌) PUnit.unit).obj 0).as) eq)

example : HE (single (show CommSq (𝟙 colors) forget forget (𝟙 point) from ⟨by simp⟩) nonmonic) := by
  let _ : Fibration forget := (isFibrant_iff_of_isTerminal forget pointTerminal).1 inferInstance
  exact (iff_forall (show CommSq (𝟙 colors) forget forget (𝟙 point) from ⟨by simp⟩)).1
    (of_isPullback (show IsPullback (𝟙 colors) forget forget (𝟙 point) from IsPullback.of_id_fst)) nonmonic

private abbrev swap : colors ⟶ colors := nerveMap (Codiscrete.functor (fun z : Codiscrete Bool ↦ !z.as))
private abbrev ids : CommSq (𝟙 colors) (𝟙 colors) (𝟙 colors) (𝟙 colors) := ⟨rfl⟩
private theorem w : 𝟙 colors ≫ swap = swap ≫ 𝟙 _ := by simp
private abbrev move := KanSquare.map swap swap swap w w
private abbrev read := pullback.fst (factor (𝟙 colors)).p (factor (𝟙 colors)).p ≫ (factor (𝟙 colors)).p
private theorem gap_read : gap ids ≫ read = 𝟙 colors := by
  change gap ids ≫ pullback.fst _ _ ≫ _ = _
  rw [gap_fst_assoc, Category.id_comp, (factor (𝟙 colors)).fac]

-- Reading through the actual new pullback returns the swapped label, not the input.
example : read.app (op ⦋0⦌) (move.app _ ((gap ids).app _ (vertex false))) = vertex true := by
  have h := gap_map ids ids swap swap swap w w swap w w
  have e : gap ids ≫ move ≫ read = swap := by rw [← Category.assoc,h,Category.assoc,gap_read,Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (vertex false)

end
end LeanFormalizations.Quasicategories.KanSquareTests
