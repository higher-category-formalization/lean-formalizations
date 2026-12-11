module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalRelativeRestriction
public import LeanFormalizations.CompleteSegalSpaces.ModelComparison

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Isofibrations under zero row

A lifting square against a zero-row map provides a vertical vertex of
the actual relative weighted limit. Lifting along the vertical
zero-boundary and projecting to both factors gives a lift in the zero
row. Applied to the relative Segal and Rezk tests, this proves that the
zero row sends Reedy fibrations between complete Segal spaces to
isofibrations of quasicategories, as in Riehl–Verity,
*Elements of ∞-Category Theory*, E.1.3, E.2.2(i), and E.3.6–E.3.7.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- A lift of the vertical zero-boundary through the actual relative
weighted restriction gives the corresponding horizontal zero-row lift. -/
theorem rowZero_hasLiftingProperty_of_relativeHorizontalRestriction
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) {K L : SSet.{u}} (i : K ⟶ L)
    (h : HasLiftingProperty (SSet.boundary 0).ι (relativeHorizontalRestriction f i)) :
    HasLiftingProperty i (rowZero.map f) := by
  refine ⟨fun {a b} s ↦ ?_⟩
  let a₀ : (Δ[0] : SSet.{u}) ⟶ horizontalWeightedLimit X K := SSet.yonedaEquiv.symm a
  let b₀ : (Δ[0] : SSet.{u}) ⟶ horizontalWeightedLimit Y L := SSet.yonedaEquiv.symm b
  have h₀ : a₀ ≫ horizontalWeightedLimitMap f K = b₀ ≫ horizontalRestriction Y i := by
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, a₀, b₀, Equiv.apply_symm_apply]
    exact s.w
  let v : (Δ[0] : SSet.{u}) ⟶ relativeHorizontalRestrictionTarget f i :=
    pullback.lift a₀ b₀ h₀
  let t : CommSq (initialBoundaryZero.to (horizontalWeightedLimit X L)) (SSet.boundary 0).ι
      (relativeHorizontalRestriction f i) v := ⟨initialBoundaryZero.hom_ext _ _⟩
  let : t.HasLift := h.sq_hasLift t
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv t.lift, ?_, ?_⟩
  · have hFirst : t.lift ≫ horizontalRestriction X i = a₀ := by
      simpa only [Category.assoc, relativeHorizontalRestriction_fst, v, pullback.lift_fst] using
        congrArg (· ≫ pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)) t.fac_right
    have hp := congrArg SSet.yonedaEquiv hFirst
    simp only [SSet.yonedaEquiv_comp, a₀, Equiv.apply_symm_apply] at hp
    exact hp
  · have hSecond : t.lift ≫ horizontalWeightedLimitMap f L = b₀ := by
      simpa only [Category.assoc, relativeHorizontalRestriction_snd, v, pullback.lift_snd] using
        congrArg (· ≫ pullback.snd (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)) t.fac_right
    have hp := congrArg SSet.yonedaEquiv hSecond
    simp only [SSet.yonedaEquiv_comp, b₀, Equiv.apply_symm_apply] at hp
    exact hp

/-- Zero row takes a Reedy fibration between complete Segal spaces to a
coherent isofibration. -/
theorem rowZero_quasicategoryIsofibrations_of_isReedyFibration {X Y : BisimplicialSet.{u}}
    {f : X ⟶ Y} (hf : IsReedyFibration f)
    (hX : IsCompleteSegalSpaceSpec X) (hY : IsCompleteSegalSpaceSpec Y) :
    SSet.quasicategoryIsofibrations (rowZero.map f) := by
  rw [SSet.quasicategoryIsofibrations_iff]
  refine ⟨?_, rowZero_hasLiftingProperty_of_relativeHorizontalRestriction f _
    (relativeHorizontalRestriction_coherentSource_rlp_monomorphisms hf hX hY _ inferInstance)⟩
  rw [SSet.innerFibration_iff]
  intro A B j hj
  obtain @⟨n, i, h₀, h₁⟩ := hj
  exact rowZero_hasLiftingProperty_of_relativeHorizontalRestriction f _
    (relativeHorizontalRestriction_innerHorn_rlp_monomorphisms hf hX.1 hY.1 n i h₀ h₁ _ inferInstance)

/-- The restricted zero-row functor sends Reedy fibrations to
isofibrations of quasicategories. -/
theorem rowZeroOnCompleteSegalSpaces_map_quasicategoryIsofibrations
    {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y) (hf : IsReedyFibration f.hom) :
    SSet.quasicategoryIsofibrations (rowZeroOnCompleteSegalSpaces.map f).hom :=
  rowZero_quasicategoryIsofibrations_of_isReedyFibration hf X.property Y.property

-- With a varying directed triangle and a varying coherent isomorphism
-- in the base, the zero-row lifting gives both equations of each square.
set_option backward.isDefEq.respectTransparency false in
example :
    let G := SSet.coherentIso.{0}
    let D := nerve (ULift.{0} (Fin 3))
    let B := G ⨯ D
    let A := G ⨯ B
    let p : A ⟶ B := prod.snd
    let f := rowZero.map (coherentNerve.map p)
    let e := coherentNerveCompRowZeroIso.{0}
    let b : D _⦋0⦌ := nerveEquiv.symm (ULift.up (1 : Fin 3))
    let β : (Δ[2] : SSet.{0}) ⟶ B :=
      prod.lift (SSet.const SSet.coherentIso.x₀) (SSet.stdSimplex.isoNerve 2).hom
    let μ : (Δ[2] : SSet.{0}) ⟶ A := prod.lift (SSet.const SSet.coherentIso.x₁) β
    let ν : G ⟶ B := prod.lift (𝟙 G) (SSet.const b)
    let ζ : G ⟶ A := prod.lift (𝟙 G) ν
    let i := (SSet.horn.{0} 2 (1 : Fin 3)).ι
    let j := SSet.coherentIso.sourceInclusion.{0}
    (∃ l, i ≫ l = i ≫ μ ≫ e.inv.app A ∧ l ≫ f = β ≫ e.inv.app B) ∧
      (∃ l, j ≫ l = j ≫ ζ ≫ e.inv.app A ∧ l ≫ f = ν ≫ e.inv.app B) := by
  intro G D B A p f e b β μ ν ζ i j
  let q : B ⟶ D := prod.snd
  have hq : SSet.quasicategoryIsofibrations q :=
    SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      (SSet.quasicategoryIsofibrations_terminal_from G)
  let : SSet.InnerFibration q := ((SSet.quasicategoryIsofibrations_iff q).1 hq).1
  let : SSet.Quasicategory B := SSet.quasicategory_of_innerFibration q
  have hp : SSet.quasicategoryIsofibrations p :=
    SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      (SSet.quasicategoryIsofibrations_terminal_from G)
  let : SSet.InnerFibration p := ((SSet.quasicategoryIsofibrations_iff p).1 hp).1
  let : SSet.Quasicategory A := SSet.quasicategory_of_innerFibration p
  have hf := rowZero_quasicategoryIsofibrations_of_isReedyFibration
    (coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hp)
    (coherentNerve_completeSegal_conditions_of_quasicategory A)
    (coherentNerve_completeSegal_conditions_of_quasicategory B)
  obtain ⟨inner, coherent⟩ := (SSet.quasicategoryIsofibrations_iff f).1 hf
  have hcomp {T : SSet.{0}} (a : T ⟶ A) (c : T ⟶ B) (h : a ≫ p = c) :
      (a ≫ e.inv.app A) ≫ f = c ≫ e.inv.app B := by
    have hh : p ≫ e.inv.app B = e.inv.app A ≫ f := e.inv.naturality p
    rw [Category.assoc, ← hh, ← Category.assoc, h]
  let s : CommSq (i ≫ μ ≫ e.inv.app A) i f (β ≫ e.inv.app B) :=
    ⟨by rw [Category.assoc, hcomp μ β (by simp [μ, p])]⟩
  let t : CommSq (j ≫ ζ ≫ e.inv.app A) j f (ν ≫ e.inv.app B) :=
    ⟨by rw [Category.assoc, hcomp ζ ν (by simp [ζ, p])]⟩
  let : s.HasLift :=
    (inner.1 i (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))).sq_hasLift s
  let : t.HasLift := coherent.sq_hasLift t
  exact ⟨⟨s.lift, s.fac_left, s.fac_right⟩, ⟨t.lift, t.fac_left, t.fac_right⟩⟩

end LeanFormalizations.CompleteSegalSpaces
