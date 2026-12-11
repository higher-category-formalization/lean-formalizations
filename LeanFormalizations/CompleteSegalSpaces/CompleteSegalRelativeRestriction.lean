module

public import LeanFormalizations.CompleteSegalSpaces.RelativeReedyFibrations
public import LeanFormalizations.CompleteSegalSpaces.Basic

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Relative Segal and Rezk lifting

For a Reedy fibration, a horizontal monomorphism gives a relative Kan
fibration. If both absolute restrictions lift against all simplicial
monomorphisms, base change and cancellation give the same lifting
property for the relative restriction. The two defining restrictions
of Riehl–Verity, *Elements of ∞-Category Theory*, E.2.1(ii–iii)
give the relative Segal and Rezk tests.
-/

@[expose] public section

open CategoryTheory Limits Opposite MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- A Reedy fibration has trivial relative lifting at a horizontal
monomorphism whenever both absolute restrictions have trivial lifting. -/
theorem relativeHorizontalRestriction_rlp_monomorphisms_of_absolute
    {X Y : BisimplicialSet.{u}} {f : X ⟶ Y} (hf : IsReedyFibration f)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (hX : (monomorphisms SSet.{u}).rlp (horizontalRestriction X i))
    (hY : (monomorphisms SSet.{u}).rlp (horizontalRestriction Y i)) :
    (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction f i) := by
  let r := relativeHorizontalRestriction f i
  let π := pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)
  have hKan := (SSet.modelCategoryQuillen.fibration_iff r).1
    ((isReedyFibration_iff_relativeHorizontalRestriction_mono f).1 hf i)
  change (fibrations SSet.{u}) r at hKan
  rw [Quasicategories.kanFibrations_eq_left_inf_right] at hKan
  have hπ : (monomorphisms SSet.{u}).rlp π :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (IsPullback.of_hasPullback (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)).flip hY
  have hComp : (monomorphisms SSet.{u}).rlp (r ≫ π) := by
    change (monomorphisms SSet.{u}).rlp
      (relativeHorizontalRestriction f i ≫
        pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction Y i))
    rw [relativeHorizontalRestriction_fst]
    exact hX
  exact Quasicategories.rlp_monomorphisms_of_rightFibrations_of_rlp_comp r π hKan.2 hπ hComp

/-- A Reedy fibration between Segal spaces has trivial relative lifting
along every horizontal inner horn. -/
theorem relativeHorizontalRestriction_innerHorn_rlp_monomorphisms
    {X Y : BisimplicialSet.{u}} {f : X ⟶ Y} (hf : IsReedyFibration f)
    (hX : IsSegalSpace X) (hY : IsSegalSpace Y)
    (n : ℕ) (i : Fin (n + 3)) (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) :
    (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction f Λ[n + 2, i].ι) := by
  apply relativeHorizontalRestriction_rlp_monomorphisms_of_absolute hf
  · rw [SSet.rlp_monomorphisms]
    exact hX.2 n i h₀ h₁
  · rw [SSet.rlp_monomorphisms]
    exact hY.2 n i h₀ h₁

/-- A Reedy fibration between complete Segal spaces has trivial relative
lifting along the coherent-isomorphism source inclusion. -/
theorem relativeHorizontalRestriction_coherentSource_rlp_monomorphisms
    {X Y : BisimplicialSet.{u}} {f : X ⟶ Y} (hf : IsReedyFibration f)
    (hX : IsCompleteSegalSpaceSpec X) (hY : IsCompleteSegalSpaceSpec Y) :
    (monomorphisms SSet.{u}).rlp
      (relativeHorizontalRestriction f SSet.coherentIso.sourceInclusion) := by
  let : Mono SSet.coherentIso.sourceInclusion.{u} := SSet.stdSimplex.isTerminalObj₀.mono_from _
  apply relativeHorizontalRestriction_rlp_monomorphisms_of_absolute hf
  · rw [SSet.rlp_monomorphisms]
    exact hX.2
  · rw [SSet.rlp_monomorphisms]
    exact hY.2

-- The product projection has two distinct sections from the walking
-- arrow. Its coherent nerve passes both relative tests against the
-- vertical 1-boundary.
set_option backward.isDefEq.respectTransparency false in
example :
    let B := nerve (Fin 2)
    let A := SSet.coherentIso.{0} ⨯ B
    let p : A ⟶ B := Limits.prod.snd
    let f := coherentNerve.map p
    ¬ Mono f ∧
      HasLiftingProperty (SSet.boundary 1).ι
        (relativeHorizontalRestriction f (SSet.horn 2 (1 : Fin 3)).ι) ∧
      HasLiftingProperty (SSet.boundary 1).ι
        (relativeHorizontalRestriction f SSet.coherentIso.sourceInclusion) := by
  intro B A p f
  have hp : SSet.quasicategoryIsofibrations p :=
    SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      (SSet.quasicategoryIsofibrations_terminal_from SSet.coherentIso)
  let : SSet.InnerFibration p := ((SSet.quasicategoryIsofibrations_iff p).1 hp).1
  let : SSet.Quasicategory A := SSet.quasicategory_of_innerFibration p
  have hf := coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hp
  have hA := coherentNerve_completeSegal_conditions_of_quasicategory A
  have hB := coherentNerve_completeSegal_conditions_of_quasicategory B
  refine ⟨?_, relativeHorizontalRestriction_innerHorn_rlp_monomorphisms hf hA.1 hB.1
      0 1 (by decide) (by decide) _ inferInstance,
    relativeHorizontalRestriction_coherentSource_rlp_monomorphisms hf hA hB _ inferInstance⟩
  intro hMono
  let : PreservesLimits rowZero.{0} := verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits
  let e : Arrow.mk (rowZero.map f) ≅ Arrow.mk p :=
    Arrow.isoMk (coherentNerveCompRowZeroIso.app A) (coherentNerveCompRowZeroIso.app B)
      (coherentNerveCompRowZeroIso.hom.naturality p).symm
  let : Mono p := ((monomorphisms SSet).arrow_mk_iso_iff e).1 (inferInstance : Mono (rowZero.map f))
  let s₀ : B ⟶ A := Limits.prod.lift (SSet.const SSet.coherentIso.x₀) (𝟙 B)
  let s₁ : B ⟶ A := Limits.prod.lift (SSet.const SSet.coherentIso.x₁) (𝟙 B)
  have h : s₀ ≫ p = s₁ ≫ p := by simp [s₀, s₁, p]
  have hs : s₀ = s₁ := (cancel_mono p).1 h
  let q : A ⟶ SSet.coherentIso.{0} := Limits.prod.fst
  have hq := congrArg (fun s => s ≫ q) hs
  change Limits.prod.lift (SSet.const SSet.coherentIso.x₀) (𝟙 B) ≫ Limits.prod.fst =
    Limits.prod.lift (SSet.const SSet.coherentIso.x₁) (𝟙 B) ≫ Limits.prod.fst at hq
  simp only [Limits.prod.lift_fst] at hq
  let b : B _⦋0⦌ := nerveEquiv.symm (0 : Fin 2)
  exact Bool.false_ne_true (congrArg (fun z : SSet.coherentIso _⦋0⦌ =>
    CategoryTheory.WalkingIso.equivBool (z.obj 0)) (ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋0⦌)) b))

end LeanFormalizations.CompleteSegalSpaces
