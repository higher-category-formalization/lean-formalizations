module

public import LeanFormalizations.CategoryTheory.CoproductSwitchAssembly

/-!
# Refining the original coproduct comparison

Choose colimit cocones for the source, target, and each mixed family. The chain below
uses those choices, returns the given comparison, and changes precisely the label of each
nonmaximal stage. In particular even the local refinement requires no general pushouts.
-/

@[expose] public section
open CategoryTheory Limits MorphismProperty
universe w z v u
namespace LeanFormalizations.CoproductSwitch
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] {I : Type w} {A B : Discrete I ⥤ C} (τ : A ⟶ B)

section Family
variable {K : Type z} [LinearOrder K] (key : I → K)

/-- The coordinates of the mixed family, prior to taking any colimits. -/
def family : K ⥤ Discrete I ⥤ C :=
  (Discrete.functor fun i ↦ coordinate (τ.app ⟨i⟩) (key i)).flip

def entering (a : K) : A ⟶ (family τ key).obj a :=
  Discrete.natTrans fun i ↦ enter (τ.app i) (key i.as) a

def leaving (a : K) : (family τ key).obj a ⟶ B :=
  Discrete.natTrans fun i ↦ exitMap (τ.app i) (key i.as) a

instance [OrderBot K] [SuccOrder K] (i : Discrete I) :
    (family τ key ⋙ (evaluation _ _).obj i).IsWellOrderContinuous :=
  inferInstanceAs (coordinate (τ.app i) (key i.as)).IsWellOrderContinuous

instance [OrderBot K] : IsIso (entering τ key ⊥) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun i ↦ enter_iso (τ.app i) (key i.as) (not_lt_of_ge bot_le)

end Family

variable [LinearOrder I]
/-- The last (top) stage is present even when the set of labels is empty. -/
abbrev sweep := family τ (fun i : I ↦ (i : WithTop I))

instance : IsIso (leaving τ (fun i : I ↦ (i : WithTop I)) ⊤) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun i ↦ exit_iso (τ.app i) (i.as : WithTop I) (WithTop.coe_lt_top _)

variable (c : (a : WithTop I) → Cocone ((sweep τ).obj a)) (hc : ∀ a, IsColimit (c a))

abbrev chain := assemble (sweep τ) c hc

section Successor
variable [SuccOrder (WithTop I)] (i : I)

/-- The bottom injection of the successor square still has domain the *original*
source of the labelled arrow. -/
def sourceLeg : A.obj ⟨i⟩ ⟶ (c i).pt :=
  enter (τ.app ⟨i⟩) (i : WithTop I) i ≫ (c i).ι.app ⟨i⟩

/-- After the switch, identify this coordinate with its original target. -/
def targetLeg : B.obj ⟨i⟩ ⟶ (c (Order.succ (i : WithTop I))).pt := by
  let _ := exit_iso (τ.app ⟨i⟩) (i : WithTop I) (Order.lt_succ_of_not_isMax (not_isMax_of_lt (WithTop.coe_lt_top i)))
  exact inv (exitMap (τ.app ⟨i⟩) (i : WithTop I) (Order.succ (i : WithTop I))) ≫ (c _).ι.app ⟨i⟩

/-- Each non-top successor square is a cobase change of exactly the named family member. -/
theorem successorSquare : IsPushout (τ.app ⟨i⟩) (sourceLeg τ c i) (targetLeg τ c i)
    ((chain τ c hc).map (homOfLE (Order.le_succ (i : WithTop I)))) := by
  let a : WithTop I := i
  let b := Order.succ a
  let g : a ⟶ b := homOfLE (Order.le_succ a)
  have hn : ¬ IsMax a := not_isMax_of_lt (WithTop.coe_lt_top i)
  have hi : ∀ j : Discrete I, j ≠ ⟨i⟩ → IsIso (((sweep τ).map g).app j) := by
    rintro ⟨j⟩ hj
    apply stationary (τ.app ⟨j⟩) (j : WithTop I) g
    rw [Order.lt_succ_iff_of_not_isMax hn]
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (fun e ↦ hj (congrArg Discrete.mk (WithTop.coe_injective e)))⟩
  have h := singlePushout ((sweep τ).map g) ⟨i⟩ hi (hc a) (hc b) ((chain τ c hc).map g)
    (leg_assemble (sweep τ) c hc g)
  let _ := enter_iso (τ.app ⟨i⟩) a (lt_irrefl a)
  let _ := exit_iso (τ.app ⟨i⟩) a (Order.lt_succ_of_not_isMax hn)
  refine h.of_iso (asIso (enter (τ.app ⟨i⟩) a a)).symm (asIso (exitMap (τ.app ⟨i⟩) a b))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (cancel_epi (enter (τ.app ⟨i⟩) a a)).mp
    change enter _ a a ≫ (coordinate _ a).map g ≫ exitMap _ a b = enter _ a a ≫ inv _ ≫ _
    rw [IsIso.hom_inv_id_assoc]
    exact (enter_map_assoc (τ.app ⟨i⟩) a g _).trans (enter_exit (τ.app ⟨i⟩) a b)
  · exact (Category.comp_id _).trans (IsIso.inv_hom_id_assoc (enter (τ.app ⟨i⟩) a a) _).symm
  · exact (Category.comp_id _).trans (IsIso.hom_inv_id_assoc (exitMap (τ.app ⟨i⟩) a b) _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end Successor

section Endpoints
variable [OrderBot (WithTop I)] {x : Cocone A} {y : Cocone B} (hx : IsColimit x) (hy : IsColimit y)

/-- Identify the original source coproduct with the first assembled stage. -/
def startIso : x.pt ≅ (c ⊥).pt := hx.coconePointsIsoOfNatIso (hc ⊥) (asIso (entering τ _ ⊥))

/-- Identify the last assembled stage with the original target coproduct. -/
def endIso : (c ⊤).pt ≅ y.pt := (hc ⊤).coconePointsIsoOfNatIso hy (asIso (leaving τ _ ⊤))

@[reassoc] theorem start_leg (i : Discrete I) : x.ι.app i ≫ (startIso τ c hc hx).hom =
    enter (τ.app i) (i.as : WithTop I) ⊥ ≫ (c ⊥).ι.app i :=
  hx.comp_coconePointsIsoOfNatIso_hom (hc _) _ i

omit [OrderBot (WithTop I)] in
@[reassoc] theorem end_leg (i : Discrete I) : (c ⊤).ι.app i ≫ (endIso τ c hc hy).hom =
    exitMap (τ.app i) (i.as : WithTop I) ⊤ ≫ y.ι.app i :=
  (hc ⊤).comp_coconePointsIsoOfNatIso_hom hy _ i

variable [SuccOrder (WithTop I)] [WellFoundedLT (WithTop I)] (m : x.pt ⟶ y.pt)
    (hm : ∀ i, x.ι.app i ≫ m = τ.app i ≫ y.ι.app i)

/-- A literal transfinite presentation of the given comparison, for independently selected
endpoint and intermediate colimits and with no assumptions about other colimits in `C`. -/
def refinement : TransfiniteCompositionOfShape (WithTop I) m where
  F := chain τ c hc
  isoBot := (startIso τ c hc hx).symm
  incl := ((coconeOfDiagramTerminal isTerminalTop (chain τ c hc)).extend (endIso τ c hc hy).hom).ι
  isColimit := (colimitOfDiagramTerminal isTerminalTop (chain τ c hc)).ofIsoColimit
    ((coconeOfDiagramTerminal isTerminalTop (chain τ c hc)).extendIso (endIso τ c hc hy))
  fac := by
    apply hx.hom_ext; intro i
    change x.ι.app i ≫ (startIso τ c hc hx).hom ≫
      (chain τ c hc).map (homOfLE (show (⊥ : WithTop I) ≤ ⊤ from le_top)) ≫ (endIso τ c hc hy).hom = _
    let g : (⊥ : WithTop I) ⟶ ⊤ := homOfLE le_top
    rw [start_leg_assoc, leg_assemble_assoc (sweep τ) c hc g i, end_leg, hm]
    exact (enter_map_assoc (τ.app i) (i.as : WithTop I) g _).trans (enter_exit_assoc ..)
/-- Through the refinement cocone each stage injection has its original labelled target.
Before the switch the leg includes the original arrow; afterwards it is an isomorphism
onto that summand followed by its injection. -/
@[reassoc] theorem stage_leg (a : WithTop I) (i : Discrete I) :
    (c a).ι.app i ≫ (refinement τ c hc hx hy m hm).incl.app a =
      exitMap (τ.app i) (i.as : WithTop I) a ≫ y.ι.app i := by
  let g : a ⟶ (⊤ : WithTop I) := homOfLE le_top
  change (c a).ι.app i ≫ (chain τ c hc).map g ≫ (endIso τ c hc hy).hom = _
  rw [leg_assemble_assoc (sweep τ) c hc g i, end_leg]
  exact map_exit_assoc (τ.app i) (i.as : WithTop I) g _

@[reassoc] theorem targetLeg_incl (i : I) :
    targetLeg τ c i ≫ (refinement τ c hc hx hy m hm).incl.app (Order.succ (i : WithTop I)) =
      y.ι.app ⟨i⟩ := by
  let _ := exit_iso (τ.app ⟨i⟩) (i : WithTop I) (Order.lt_succ_of_not_isMax (not_isMax_of_lt (WithTop.coe_lt_top i)))
  rw [targetLeg, Category.assoc, stage_leg]
  exact IsIso.inv_hom_id_assoc _ _

@[reassoc] theorem sourceLeg_incl (i : I) :
    sourceLeg τ c i ≫ (refinement τ c hc hx hy m hm).incl.app (i : WithTop I) =
      τ.app ⟨i⟩ ≫ y.ι.app ⟨i⟩ := by
  rw [sourceLeg, Category.assoc, stage_leg, enter_exit_assoc]

/-- The same presentation as a Mathlib transfinite composition in the left class. Only
stability under cobase change is needed to give the successor membership proofs. -/
def refinementIn (W : MorphismProperty C) [W.IsStableUnderCobaseChange]
    (hτ : ∀ i, W (τ.app i)) : W.TransfiniteCompositionOfShape (WithTop I) m where
  __ := refinement τ c hc hx hy m hm
  map_mem a ha := by
    induction a using WithTop.recTopCoe with
    | top => exact (ha isMax_top).elim
    | coe i => exact W.of_isPushout (successorSquare τ c hc i).flip (hτ ⟨i⟩)

end Endpoints
end
end LeanFormalizations.CoproductSwitch