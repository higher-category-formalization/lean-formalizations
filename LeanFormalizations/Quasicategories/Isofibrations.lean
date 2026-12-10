module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Isofibrations of quasicategories

The lifting criterion for isofibrations between quasicategories tests the inner
horns and the source inclusion of the walking coherent isomorphism. For the
comparison with the edge-lifting formulation, see
`Isofibration.of_hasLiftingProperty_vertex` in
`Shamrock-Frost/atoms-formal` at `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite
open scoped Simplicial

universe u

namespace SSet

/-- The inclusion of the source of the walking coherent isomorphism. -/
def coherentIso.sourceInclusion : Δ[0] ⟶ coherentIso.{u} :=
  yonedaEquiv.symm coherentIso.x₀

/-- The walking coherent isomorphism lifts against every simplicial monomorphism over a point.
Extend the function on vertices, then use the unique arrows between them in `WalkingIso`. -/
theorem coherentIso.rlp_terminal_from :
    (monomorphisms SSet.{u}).rlp (terminal.from coherentIso.{u}) := by
  intro X Y i hi
  let _ : Mono i := hi
  constructor
  intro f g sq
  let v (d : SimplexCategoryᵒᵖ) (j : Fin (d.unop.len + 1)) :=
    (SimplexCategory.const ⦋0⦌ d.unop j).op
  let endpoints (x : X _⦋0⦌) : WalkingIso.{u} := (f.app (op ⦋0⦌) x).obj 0
  let extend := Function.extend (i.app (op ⦋0⦌)) endpoints (fun _ ↦ WalkingIso.zero)
  let l : Y ⟶ coherentIso.{u} :=
    { app d := ↾fun y ↦ Codiscrete.functor (fun j ↦ (extend (Y.map (v d j) y)).as)
      naturality {d e} h := by
        apply ConcreteCategory.hom_ext
        intro y
        refine CategoryTheory.Functor.ext ?_ ?_
        · intro j
          change extend (Y.map (v e j) (Y.map h y)) = extend (Y.map (v d (h.unop.toOrderHom j)) y)
          have hv : h ≫ v e j = v d (h.unop.toOrderHom j) := by
            change h.unop.op ≫ (SimplexCategory.const ⦋0⦌ e.unop j).op = _
            rw [← op_comp, SimplexCategory.const_comp]
          rw [← ConcreteCategory.comp_apply, ← Y.map_comp, hv]
        · intros
          apply Subsingleton.elim }
  refine CommSq.HasLift.mk' ⟨l, ?_, terminal.hom_ext _ _⟩
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro j
    change extend (Y.map (v d j) (i.app d x)) = (f.app d x).obj j
    have h : i.app (op ⦋0⦌) (X.map (v d j) x) = Y.map (v d j) (i.app d x) :=
      ConcreteCategory.congr_hom (i.naturality (v d j)) x
    have hinj := (mono_iff_injective (i.app (op ⦋0⦌))).1 inferInstance
    calc
      _ = extend (i.app (op ⦋0⦌) (X.map (v d j) x)) := congrArg extend h.symm
      _ = endpoints (X.map (v d j) x) := hinj.extend_apply endpoints _ _
      _ = _ := congrArg (fun s : coherentIso.{u} _⦋0⦌ ↦ s.obj 0)
        (ConcreteCategory.congr_hom (f.naturality (v d j)) x)
  · intros
    apply Subsingleton.elim

-- Lift the boundary of the edge between the two distinct vertices.
example : ∃ l : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u},
    (boundary 1).ι ≫ l = (boundary 1).ι ≫ yonedaEquiv.symm coherentIso.hom.edge := by
  let i := (boundary.{u} 1).ι
  let edge := yonedaEquiv.symm coherentIso.hom.edge
  have := coherentIso.rlp_terminal_from i (show Mono i from inferInstance)
  have sq : CommSq (i ≫ edge) i (terminal.from coherentIso) (terminal.from Δ[1]) :=
    ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- Maps lifting against both the inner horns and the source inclusion of the
walking coherent isomorphism. This is the isofibration lifting criterion between
quasicategories. -/
def quasicategoryIsofibrations : MorphismProperty SSet.{u} :=
  innerFibrations ⊓ (ofHoms (fun _ : Unit ↦ coherentIso.sourceInclusion.{u})).rlp
deriving IsMultiplicative, RespectsIso, IsStableUnderBaseChange, IsStableUnderRetracts

theorem quasicategoryIsofibrations_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    quasicategoryIsofibrations p ↔
      InnerFibration p ∧ HasLiftingProperty coherentIso.sourceInclusion p := by
  rw [quasicategoryIsofibrations, inf_iff, innerFibration_iff,
    rlp_ofHoms_iff_hasLiftingProperty]

/-- Every quasicategory satisfies the isofibration lifting criterion over a point. -/
theorem quasicategoryIsofibrations_terminal_from (Q : SSet.{u}) [Quasicategory Q] :
    quasicategoryIsofibrations (terminal.from Q) := by
  refine (quasicategoryIsofibrations_iff _).2 ⟨inferInstance, ⟨?_⟩⟩
  intro f g sq
  refine CommSq.HasLift.mk' ⟨SSet.const (yonedaEquiv f), ?_, terminal.hom_ext _ _⟩
  rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

-- The walking arrow is a quasicategory with a noninvertible arrow.
example : quasicategoryIsofibrations (terminal.from (nerve (Fin 2))) :=
  quasicategoryIsofibrations_terminal_from _

-- A lift of the identity square would have to reach the other endpoint.
example : ¬ quasicategoryIsofibrations coherentIso.sourceInclusion.{u} := by
  intro h
  have := ((quasicategoryIsofibrations_iff _).1 h).2
  have sq : CommSq (𝟙 _) coherentIso.sourceInclusion.{u} coherentIso.sourceInclusion.{u}
      (𝟙 _) := ⟨by simp⟩
  have h₀₁ := congrArg (fun f : coherentIso.{u} ⟶ coherentIso.{u} ↦
    f.app (op ⦋0⦌) coherentIso.x₁) sq.fac_right
  change coherentIso.x₀ = coherentIso.x₁ at h₀₁
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) h₀₁)

end SSet
