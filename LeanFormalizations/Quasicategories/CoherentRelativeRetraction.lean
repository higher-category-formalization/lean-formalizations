module

public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Relative coherent homotopies along categorical anodyne extensions

The restriction of a function space into a quasicategory along a monomorphic
categorical equivalence lifts every monomorphism. The coherent homotopy of
two lifts over a fixed base gives a homotopy of the original maps fixing
their common restriction. In particular, a retraction of a monomorphic
categorical equivalence of quasicategories has a coherent deformation
fixing the source.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst lift snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Two maps that agree after a monomorphic categorical equivalence are
coherently homotopic relative to their common restriction. -/
theorem exists_coherentHomotopy_relative_of_categoricalAnodyneExtension
    {A B Q : SSet.{u}} [Q.Quasicategory] {i : A ⟶ B}
    (hi : categoricalAnodyneExtensions i) {f g : B ⟶ Q} (hfg : i ≫ f = i ≫ g) :
    ∃ H : B ⊗ coherentIso.{u} ⟶ Q,
      lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ H = f ∧
      lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ H = g ∧
      (i ▷ coherentIso.{u}) ≫ H = fst A coherentIso ≫ i ≫ f := by
  let p := (pre i).app Q
  have pointRestriction (t : B ⟶ Q) :
      functionSpaceDiagramPoint t ≫ p = functionSpaceDiagramPoint (i ≫ t) := by
    apply SSet.yonedaEquiv.injective
    simpa only [p, SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
      functionSpaceVertexEquiv_pre i t
  obtain ⟨K, h₀, h₁, hK⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (hi.rlp_pre (Q := Q)) (pointRestriction f)
    ((pointRestriction g).trans (congrArg functionSpaceDiagramPoint hfg.symm))
  let z : coherentIso.{u} ⟶ (Δ[0] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let d := lift z (𝟙 coherentIso.{u})
  let k := d ≫ K
  have endpoint (x : coherentIso.{u} _⦋0⦌) (t : B ⟶ Q)
      (ht : lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const x) ≫ K = functionSpaceDiagramPoint t) :
      lift (𝟙 B) (SSet.const x) ≫ uncurry k = t := by
    let e : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const x
    have he : e ≫ d = lift (𝟙 (Δ[0] : SSet.{u})) e := by
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id]
      exact congrArg (fun a ↦ lift a e) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hk : e ≫ k = functionSpaceDiagramPoint t := by
      rw [← Category.assoc, he, ht]
    have hPoint :
        uncurry (functionSpaceDiagramPoint t) = fst B (Δ[0] : SSet.{u}) ≫ t := by
      have hConst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
          𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [hConst, Category.id_comp] using
        uncurry_functionSpaceDiagramPoint t (Δ[0] : SSet.{u})
    have hLift : lift (𝟙 B) (SSet.const x) =
        lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : B ⟶ Δ[0]) ≫ (B ◁ e) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [e, SSet.comp_const]
    rw [hLift, Category.assoc, ← uncurry_natural_left, hk, hPoint,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  refine ⟨uncurry k, endpoint _ _ h₀, endpoint _ _ h₁, ?_⟩
  rw [← uncurry_pre_app, Category.assoc, hK, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, uncurry_functionSpaceDiagramPoint]

/-- A monomorphic categorical equivalence between quasicategories admits a
strict retraction and a coherent homotopy of the section composite to the
identity, fixing the source. -/
theorem exists_coherentDeformationRetraction_of_categoricalAnodyneExtension
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {i : A ⟶ B}
    (hi : categoricalAnodyneExtensions i) :
    ∃ r : B ⟶ A, i ≫ r = 𝟙 A ∧
      ∃ H : B ⊗ coherentIso.{u} ⟶ B,
        lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ H = r ≫ i ∧
        lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ H = 𝟙 B ∧
        (i ▷ coherentIso.{u}) ≫ H = fst A coherentIso ≫ i := by
  let : Mono i := hi.1
  obtain ⟨r, hr⟩ := extends_of_mono_categoricalEquivalence i hi.2 (𝟙 A)
  have h : i ≫ (r ≫ i) = i ≫ 𝟙 B := by rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  obtain ⟨H, h₀, h₁, hrel⟩ := exists_coherentHomotopy_relative_of_categoricalAnodyneExtension hi h
  exact ⟨r, hr, H, h₀, h₁, by rw [hrel, ← Category.assoc i r i, hr, Category.id_comp]⟩

-- Fix the whole walking-arrow factor at the source of the coherent interval.
example :
    let A := nerve (Fin 2)
    let B := A ⨯ coherentIso.{0}
    let i : A ⟶ B := prod.lift (𝟙 A) (SSet.const coherentIso.x₀)
    ∃ r : B ⟶ A, i ≫ r = 𝟙 A ∧
      ∃ H : B ⊗ coherentIso.{0} ⟶ B,
        lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ H = r ≫ i ∧
        lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ H = 𝟙 B ∧
        (i ▷ coherentIso.{0}) ≫ H = fst A coherentIso ≫ i := by
  intro A B i
  let p : B ⟶ A := prod.fst
  have hp : (monomorphisms SSet).rlp p :=
    (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' A coherentIso).flip
      coherentIso.rlp_terminal_from
  have hpi : i ≫ p = 𝟙 A := prod.lift_fst _ _
  have hi : categoricalAnodyneExtensions i := by
    refine ⟨mono_of_mono_fac hpi, categoricalEquivalences.of_postcomp i p
      (categoricalEquivalence_of_rlp_monomorphisms hp) ?_⟩
    rw [hpi]
    exact categoricalEquivalences.of_isIso _
  let : InnerFibration p := ⟨fun _ _ j hj ↦ hp j (innerHornInclusions_le_monomorphisms j hj)⟩
  let : B.Quasicategory := quasicategory_of_innerFibration p
  exact exists_coherentDeformationRetraction_of_categoricalAnodyneExtension hi

end LeanFormalizations.Quasicategories
