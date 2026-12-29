module

public import LeanFormalizations.Quasicategories.WeakContractibility
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import LeanFormalizations.Quasicategories.KanVertexFiberCriterion
import LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChange
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import all LeanFormalizations.Quasicategories.PullbackRelativeDeformation

/-!
# Detecting trivial Kan fibrations on components of the base

[Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Lemma 4.4.13, p.854](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=53).
No fibrancy hypothesis on the base is needed. Pulling back the two endpoint
inclusions along a Kan fibration gives anodyne maps. Thus contractibility
of strict fibers descends to components, even for zigzags of directed edges.

Mathlib [components](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/PiZero.lean#L30-L101)
by Joël Riou (copyright 2026), [edge endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L872-L886)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright 2021
Kim Morrison), and [slice pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Over/Pullback.lean#L57-L65)
by Bhavik Mehta and Andrew Yang (copyright 2021 Bhavik Mehta).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.KanFiberComponents

variable {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]

theorem fiber_kan (v : (Δ[0] : SSet.{u}) ⟶ B) : KanComplex (pullback p v) := by
  have : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  have := kanFibration_pullback_snd p v
  exact isFibrant_of_fibration (pullback.snd p v)

/-- RV Lemma 4.4.13. Triviality is tested using strict vertex fibers. -/
theorem trivial_iff :
    (monomorphisms SSet.{u}).rlp p ↔
      ∀ v : (Δ[0] : SSet.{u}) ⟶ B, IsWeaklyContractible (pullback p v) := by
  constructor
  · intro h v
    have := fiber_kan p v
    apply (isWeaklyContractible_iff_rlp_monomorphisms _).mpr
    let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
    have h' := (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback p v) h
    exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk' (pullback.snd p v) (terminal.from (pullback p v))
        (Iso.refl _) e (terminal.hom_ext _ _))).mp h'
  · intro h
    apply rlp_monomorphisms_of_fibration_of_trivial_vertexFibers p
    intro v
    have := fiber_kan p v
    exact (isWeaklyContractible_iff_rlp_monomorphisms _).mp (h v)

private theorem via_endpoint (σ : (Δ[1] : SSet.{u}) ⟶ B)
    (i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (hi : anodyneExtensions i) :
    IsWeaklyContractible (pullback p (i ≫ σ)) ↔ IsWeaklyContractible (pullback σ p) := by
  let j : Over.mk (i ≫ σ) ⟶ Over.mk σ := Over.homMk i
  refine Iff.trans ?_ (isWeaklyContractible_iff_of_anodyneExtensions
    (anodyneExtensions_slicePullback_of_kanFibration p j hi))
  exact isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map
    (pullbackSymmetry p (i ≫ σ)).hom (by infer_instance)

theorem along_edge {x y : B _⦋0⦌} (e : Edge x y) :
    IsWeaklyContractible (pullback p (yonedaEquiv.symm x)) ↔
      IsWeaklyContractible (pullback p (yonedaEquiv.symm y)) := by
  rw [← e.δ_one_yonedaEquiv_symm, ← e.δ_zero_yonedaEquiv_symm]
  exact (via_endpoint p _ _ CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne).trans
    (via_endpoint p _ _ anodyneExtensions_terminalVertexStdSimplexOne).symm

theorem along_component {x y : B _⦋0⦌} (h : π₀.mk x = π₀.mk y) :
    IsWeaklyContractible (pullback p (yonedaEquiv.symm x)) ↔
      IsWeaklyContractible (pullback p (yonedaEquiv.symm y)) := by
  let P : π₀ B → Prop := π₀.lift (fun z ↦ IsWeaklyContractible (pullback p (yonedaEquiv.symm z)))
    (fun _ _ e ↦ propext (along_edge p e))
  exact iff_of_eq (congrArg P h)

/-- Any family meeting every connected component suffices. -/
theorem trivial_iff_representatives {I : Type*} (r : I → B _⦋0⦌)
    (hr : Function.Surjective (fun i ↦ π₀.mk (r i))) :
    (monomorphisms SSet.{u}).rlp p ↔
      ∀ i, IsWeaklyContractible (pullback p (yonedaEquiv.symm (r i))) := by
  rw [trivial_iff]
  refine ⟨fun h i ↦ h _, fun h v ↦ ?_⟩
  obtain ⟨i, hi⟩ := hr (π₀.mk (yonedaEquiv v))
  simpa only [Equiv.symm_apply_apply] using (along_component p hi).mp (h i)

/-- Base change along a map surjective on components detects triviality.
No lifting condition is required of the change of base itself. -/
theorem trivial_iff_pullback {D A : SSet.{u}} {q : D ⟶ A} {a : D ⟶ E} {b : A ⟶ B}
    (sq : IsPullback a q p b) (hb : Function.Surjective (mapπ₀ b)) :
    (monomorphisms SSet.{u}).rlp p ↔ (monomorphisms SSet.{u}).rlp q := by
  refine ⟨fun h ↦ (monomorphisms SSet.{u}).rlp.of_isPullback sq h, fun h ↦ ?_⟩
  have hr : Function.Surjective (fun x : A _⦋0⦌ ↦ π₀.mk (b.app _ x)) :=
    hb.comp π₀.mk_surjective
  apply (trivial_iff_representatives p (b.app _) hr).mpr
  intro x
  let v := yonedaEquiv.symm x
  have eq : yonedaEquiv.symm (b.app _ x) = v ≫ b := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, show yonedaEquiv v = x from
      Equiv.apply_symm_apply _ _]
  rw [eq]
  have := fiber_kan p (v ≫ b)
  apply (isWeaklyContractible_iff_rlp_monomorphisms _).mpr
  let k := IsPullback.of_hasPullback q v
  have hq := (monomorphisms SSet.{u}).rlp.of_isPullback k h
  let e := (k.paste_horiz sq).isoPullback
  let pt := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk' (pullback.snd q v) (terminal.from (pullback p (v ≫ b)))
      e pt (terminal.hom_ext _ _))).mp hq

end LeanFormalizations.Quasicategories.KanFiberComponents
