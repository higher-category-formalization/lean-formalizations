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

The vertex equivalence uses the codiscrete nerve in
[Mathlib's coherent interval](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean)
by the Johns Hopkins Category Theory Seminar and Arnoud van der Leer (Apache-2.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite
open scoped Simplicial

universe u

namespace SSet

/-- The inclusion of the source of the walking coherent isomorphism. -/
def coherentIso.sourceInclusion : Δ[0] ⟶ coherentIso.{u} :=
  yonedaEquiv.symm coherentIso.x₀

/-- The inclusion of the source is the constant simplex at that vertex. -/
theorem coherentIso.sourceInclusion_eq_const :
    coherentIso.sourceInclusion.{u} = SSet.const coherentIso.x₀ :=
  SSet.yonedaEquiv_symm_zero _

/-- Maps into the walking coherent isomorphism are determined by their vertex assignments.
The inverse sends a simplex to the unique chain of arrows with its assigned vertices. -/
@[expose]
def coherentIso.homEquivVertices (X : SSet.{u}) :
    (X ⟶ coherentIso.{u}) ≃ (X _⦋0⦌ → WalkingIso.{u}) where
  toFun f x := (f.app (op ⦋0⦌) x).obj 0
  invFun vertices :=
    { app d := ↾fun x ↦ Codiscrete.functor (fun j ↦
        (vertices (X.map (SimplexCategory.const ⦋0⦌ d.unop j).op x)).as)
      naturality {d e} h := by
        apply ConcreteCategory.hom_ext
        intro x
        refine CategoryTheory.Functor.ext ?_ ?_
        · intro j
          change vertices (X.map (SimplexCategory.const ⦋0⦌ e.unop j).op (X.map h.unop.op x)) =
            vertices (X.map (SimplexCategory.const ⦋0⦌ d.unop (h.unop.toOrderHom j)).op x)
          rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, SimplexCategory.const_comp]
        · intros
          apply Subsingleton.elim }
  left_inv f := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro j
      exact congrArg (fun s : coherentIso.{u} _⦋0⦌ ↦ s.obj 0)
        (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ d.unop j).op) x)
    · intros
      apply Subsingleton.elim
  right_inv vertices := by
    funext x
    change vertices (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = vertices x
    simp

/-- Vertex evaluation into the coherent interval commutes with precomposition. -/
theorem coherentIso.homEquivVertices_comp_apply {X Y : SSet.{u}} (i : X ⟶ Y)
    (f : Y ⟶ coherentIso) (x : X _⦋0⦌) :
    coherentIso.homEquivVertices X (i ≫ f) x =
      coherentIso.homEquivVertices Y f (i.app (op ⦋0⦌) x) := rfl

/-- The walking coherent isomorphism lifts against every simplicial monomorphism over a point. -/
theorem coherentIso.rlp_terminal_from :
    (monomorphisms SSet.{u}).rlp (terminal.from coherentIso.{u}) := by
  intro X Y i hi
  let _ : Mono i := hi
  constructor
  intro f g sq
  let vertices := coherentIso.homEquivVertices X f
  let extend := Function.extend (i.app (op ⦋0⦌)) vertices (fun _ ↦ WalkingIso.zero)
  refine CommSq.HasLift.mk' ⟨(coherentIso.homEquivVertices Y).symm extend, ?_,
    terminal.hom_ext _ _⟩
  apply (coherentIso.homEquivVertices X).injective
  funext x
  rw [coherentIso.homEquivVertices_comp_apply, Equiv.apply_symm_apply]
  have hinj := (mono_iff_injective (i.app (op ⦋0⦌))).1 inferInstance
  exact hinj.extend_apply vertices _ x

-- Assign the two walking-arrow vertices to the two different interval vertices.
example : ∃ f : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u},
    coherentIso.homEquivVertices _ f (SSet.stdSimplex.obj₀Equiv.symm 0) = WalkingIso.zero ∧
    coherentIso.homEquivVertices _ f (SSet.stdSimplex.obj₀Equiv.symm 1) = WalkingIso.one := by
  let vertices (v : (Δ[1] : SSet.{u}) _⦋0⦌) :=
    if SSet.stdSimplex.obj₀Equiv v = 0 then WalkingIso.zero else WalkingIso.one
  refine ⟨(coherentIso.homEquivVertices _).symm vertices, ?_⟩
  rw [Equiv.apply_symm_apply]
  simp only [vertices, Equiv.apply_symm_apply]
  decide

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
