module

public import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
public import LeanFormalizations.Quasicategories.OvercategoryRelativeAnodyne
public import LeanFormalizations.Quasicategories.IteratedOvercategoryRelative

/-!
# Cartesian edge marks along coherent paths in a strict slice fiber

The coherent interval endpoints are left anodyne and retract onto the
point. A coherent path over a strictly constant image diagram gives the
same trivial-lifting test at both endpoints. In the actual strict slice
fiber, the iterated relative overcategory comparison identifies this
test with the Cartesian mark on the two represented edges.

This supplies the marking transfer in the proof of HTT Proposition 2.4.2.4.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private def swapVertexLabel (v : coherentIso.{u} _⦋0⦌) : WalkingIso.{u} :=
  WalkingIso.equivBool.symm (!WalkingIso.equivBool (v.obj 0))

private def swapCoherentVertices : coherentIso.{u} ⟶ coherentIso.{u} :=
  (coherentIso.homEquivVertices _).symm swapVertexLabel

private theorem swapCoherentVertices_label (v : coherentIso.{u} _⦋0⦌) :
    ((swapCoherentVertices.app (op ⦋0⦌)) v).obj 0 = swapVertexLabel v :=
  congrFun ((coherentIso.homEquivVertices _).apply_symm_apply swapVertexLabel) v

private theorem swapCoherentVertices_involutive :
    swapCoherentVertices.{u} ≫ swapCoherentVertices = 𝟙 coherentIso.{u} := by
  apply (coherentIso.homEquivVertices _).injective
  funext v
  rw [coherentIso.homEquivVertices_comp_apply]
  change ((swapCoherentVertices.app (op ⦋0⦌)) ((swapCoherentVertices.app (op ⦋0⦌)) v)).obj 0 = v.obj 0
  rw [swapCoherentVertices_label]
  unfold swapVertexLabel
  rw [swapCoherentVertices_label]
  simp [swapVertexLabel]

private theorem swap_source :
    coherentIso.sourceInclusion.{u} ≫ swapCoherentVertices = SSet.const coherentIso.x₁ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro j
    fin_cases j
    exact (swapCoherentVertices_label coherentIso.x₀).trans (by rfl)
  · intros
    apply Subsingleton.elim

/-- The involution exchanging the two vertices of the walking coherent isomorphism. -/
def coherentEndpointSwap : coherentIso.{u} ≅ coherentIso.{u} :=
  ⟨swapCoherentVertices, swapCoherentVertices,
    swapCoherentVertices_involutive, swapCoherentVertices_involutive⟩

/-- The involution sends the actual source inclusion to the actual target. -/
theorem sourceInclusion_comp_coherentEndpointSwap :
    coherentIso.sourceInclusion.{u} ≫ coherentEndpointSwap.hom = SSet.const coherentIso.x₁ :=
  swap_source

/-- The actual target inclusion of the coherent interval is left anodyne. -/
theorem leftAnodyneExtensions_coherentTarget :
    leftAnodyneExtensions (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) := by
  let e := coherentEndpointSwap.{u}
  rw [← sourceInclusion_comp_coherentEndpointSwap]
  change leftFibrations.llp (coherentIso.sourceInclusion ≫ e.hom)
  let : IsIso e.hom := e.isIso_hom
  exact leftFibrations.llp.comp_mem _ e.hom leftAnodyneExtensions_coherentSource
    (leftFibrations.llp.of_isIso e.hom)

/-- Postcomposition of actual overcategories preserves the inner fibration property. -/
theorem innerFibration_leftJoinExtensionsPostcomp {K X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q] :
    SSet.InnerFibration (leftJoinExtensionsPostcomp p q) := by
  let f := leftJoinExtensionsRelativeProjection p q
  let g := pullback.snd q (leftJoinExtensionsProjection (p ≫ q))
  have hf : SSet.innerFibrations f :=
    rightFibrations_le_innerFibrations _ (rightFibrations_leftJoinExtensionsRelativeProjection p q)
  have hg : SSet.innerFibrations g :=
    SSet.innerFibrations.pullback_snd _ _ ((SSet.innerFibration_iff q).1 inferInstance)
  have h := SSet.innerFibrations.comp_mem f g hf hg
  rw [leftJoinExtensionsRelativeProjection_snd] at h
  exact (SSet.innerFibration_iff _).2 h

/-- A coherent path over a strictly constant image diagram induces the
same trivial-lifting test at its two endpoints. -/
theorem rlp_monomorphisms_relativeProjection_coherentEndpoints_iff
    {X Y : SSet.{u}} (q : X ⟶ Y) [SSet.InnerFibration q]
    (a : SSet.coherentIso.{u} ⟶ X) (b : (Δ[0] : SSet.{u}) ⟶ Y)
    (hab : a ≫ q = SSet.stdSimplex.isTerminalObj₀.from _ ≫ b) :
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection ((SSet.const SSet.coherentIso.x₀ : Δ[0] ⟶ _) ≫ a) q) ↔
      (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection ((SSet.const SSet.coherentIso.x₁ : Δ[0] ⟶ _) ≫ a) q) := by
  let P := (Δ[0] : SSet.{u})
  let T := SSet.coherentIso.{u}
  let r : T ⟶ P := SSet.stdSimplex.isTerminalObj₀.from _
  have hab' : a ≫ q = r ≫ b := hab
  have he (k : P ⟶ T) : r ≫ (k ≫ a) ≫ q = a ≫ q := by
    calc
      _ = (r ≫ k ≫ r) ≫ b := by simp only [Category.assoc, hab']
      _ = r ≫ b := congrArg (· ≫ b) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      _ = _ := hab.symm
  have h₀ : leftAnodyneExtensions (SSet.const SSet.coherentIso.x₀ : P ⟶ T) := by
    rw [← SSet.coherentIso.sourceInclusion_eq_const]
    exact leftAnodyneExtensions_coherentSource
  let e (k : P ⟶ T) (hk : leftAnodyneExtensions k) :=
    rlp_monomorphisms_leftJoinExtensionsRelativeProjection_iff_of_retract k hk r
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) a q (he k)
  exact (e _ h₀).symm.trans (e _ leftAnodyneExtensions_coherentTarget)

open scoped Simplicial

/-- Two edges represented by the endpoints of a coherent path in the actual
strict slice fiber have the same Cartesian mark. -/
theorem isCartesianEdge_iff_coherentPath_in_strictSliceFiber
    {X Y : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ X) (q : X ⟶ Y)
    [SSet.InnerFibration q] (s : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions (p ≫ q))
    (u : SSet.coherentIso.{u} ⟶ pullback (leftJoinExtensionsPostcomp p q) s) :
    let h := leftJoinExtensionsPostcomp p q
    let a := u ≫ pullback.fst h s
    let c₀ := a.app (Opposite.op ⦋0⦌) SSet.coherentIso.x₀
    let c₁ := a.app (Opposite.op ⦋0⦌) SSet.coherentIso.x₁
    IsCartesianEdge q ((simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram p c₀) ↔
      IsCartesianEdge q ((simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram p c₁) := by
  dsimp only
  let h := leftJoinExtensionsPostcomp p q
  let a := u ≫ pullback.fst h s
  let : SSet.InnerFibration h := innerFibration_leftJoinExtensionsPostcomp p q
  have ha : a ≫ h = SSet.stdSimplex.isTerminalObj₀.from _ ≫ s := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have iff₀ := isCartesianEdge_iff_rlp_iteratedRelativeProjection p q
    (a.app (Opposite.op ⦋0⦌) SSet.coherentIso.x₀)
  have iff₁ := isCartesianEdge_iff_rlp_iteratedRelativeProjection p q
    (a.app (Opposite.op ⦋0⦌) SSet.coherentIso.x₁)
  have mid := rlp_monomorphisms_relativeProjection_coherentEndpoints_iff h a s ha
  let R (z : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) :=
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection z h)
  have e₀ := congrArg R (SSet.const_comp SSet.coherentIso.x₀ a)
  have e₁ := congrArg R (SSet.const_comp SSet.coherentIso.x₁ a)
  change R (SSet.const SSet.coherentIso.x₀ ≫ a) ↔ R (SSet.const SSet.coherentIso.x₁ ≫ a) at mid
  rw [e₀, e₁] at mid
  exact iff₀.trans (mid.trans iff₁.symm)

end LeanFormalizations.Quasicategories
