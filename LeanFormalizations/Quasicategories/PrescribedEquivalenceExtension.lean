module

public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
public import LeanFormalizations.Quasicategories.EquivalenceCore

import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Extension of a prescribed equivalence cylinder

An equivalence in a function simplicial set extends along a simplicial
monomorphism when its new source is prescribed. This is the first extension
step in a proof of HTT Lemma 2.4.6.3. We extend along the coherent interval and
then restrict back to its forward edge.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open CartesianMonoidalCategory (fst lift snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Extend a coherent interval along a simplicial monomorphism with its
source fixed. Both the source and the restriction are preserved strictly. -/
theorem exists_coherentCylinder_extension_of_mono
    {A B Q : SSet.{u}} [Q.Quasicategory] (i : A ⟶ B) [Mono i] (g : B ⟶ Q)
    (h : A ⊗ coherentIso.{u} ⟶ Q)
    (hSource : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ h = i ≫ g) :
    ∃ H : B ⊗ coherentIso.{u} ⟶ Q,
      lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ H = g ∧ (i ▷ coherentIso.{u}) ≫ H = h := by
  let j := coherentIso.sourceInclusion.{u}
  let : Mono j := stdSimplex.isTerminalObj₀.mono_from _
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  have hA : A ◁ j = fst A (Δ[0] : SSet.{u}) ≫ lift (𝟙 A) (SSet.const coherentIso.x₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [j, coherentIso.sourceInclusion_eq_const, SSet.comp_const]
  have hGlue : (i ▷ (Δ[0] : SSet.{u})) ≫ fst B Δ[0] ≫ g = (A ◁ j) ≫ h := by
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hA, Category.assoc, hSource]
  let a := P.isPushout.desc (fst B Δ[0] ≫ g) h hGlue
  have ha₀ : P.inl ≫ a = fst B Δ[0] ≫ g := P.isPushout.inl_desc _ _ _
  have ha₁ : P.inr ≫ a = h := P.isPushout.inr_desc _ _ _
  have hP := categoricalAnodyneExtensions_pushoutObjObjι P
    (Or.inr coherentIso.categoricalEquivalence_sourceInclusion)
  have hQ := (quasicategory_iff_categoricalFibrations_terminal_from Q).1 inferInstance
  have sq : CommSq a P.ι (terminal.from Q) (terminal.from (B ⊗ coherentIso.{u})) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hQ P.ι hP).sq_hasLift sq).exists_lift
  let b := lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : B ⟶ Δ[0])
  have hB : b ≫ (B ◁ j) = lift (𝟙 B) (SSet.const coherentIso.x₀) := by
    dsimp only [b, j]
    rw [CartesianMonoidalCategory.lift_whiskerLeft, coherentIso.sourceInclusion_eq_const,
      SSet.comp_const]
  have hP₀ : P.inl ≫ P.ι = B ◁ j := P.inl_ι
  have hP₁ : P.inr ≫ P.ι = i ▷ coherentIso.{u} := P.inr_ι
  have hLeft : (B ◁ j) ≫ l.l = fst B Δ[0] ≫ g := by
    rw [← hP₀, Category.assoc, l.fac_left, ha₀]
  refine ⟨l.l, ?_, ?_⟩
  · rw [← hB, Category.assoc, hLeft,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [← hP₁, Category.assoc, l.fac_left, ha₁]

/-- Extend a standard equivalence cylinder along a simplicial monomorphism,
keeping the source and the whole prescribed cylinder on the subshape. -/
theorem exists_equivalenceCylinder_extension_of_mono
    {A B Q : SSet.{u}} [Q.Quasicategory] (i : A ⟶ B) [Mono i] (g : B ⟶ Q)
    (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ Q) (hSource : SSet.ι₀ ≫ h = i ≫ g)
    (hEquiv : Nonempty (Edge.mk' (yonedaEquiv (curry h))).InvStruct) :
    ∃ H : B ⊗ (Δ[1] : SSet.{u}) ⟶ Q,
      SSet.ι₀ ≫ H = g ∧ (i ▷ (Δ[1] : SSet.{u})) ≫ H = h ∧
        Nonempty (Edge.mk' (yonedaEquiv (curry H))).InvStruct := by
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge
  have hPoint : j.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀ := by
    have hj : stdSimplex.δ (1 : Fin 2) ≫ j = SSet.const coherentIso.x₀ := by
      dsimp only [j]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, yonedaEquiv_symm_zero]
    have hv := congrArg yonedaEquiv hj
    simpa only [yonedaEquiv_comp, stdSimplex.δ_one_eq_const, yonedaEquiv_const] using hv
  have hEndpoint (T : SSet.{u}) : SSet.ι₀ ≫ (T ◁ j) =
      lift (𝟙 T) (SSet.const coherentIso.x₀) := by
    rw [SSet.ι₀, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp, hPoint]
  obtain ⟨k, hk⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension (curry h)).1 hEquiv
  have hk' : (A ◁ j) ≫ uncurry k = h := by
    rw [← uncurry_natural_left, hk, uncurry_curry]
  have hSource' : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ uncurry k = i ≫ g := by
    rw [← hEndpoint, Category.assoc, hk', hSource]
  obtain ⟨H, h₀, hA⟩ := exists_coherentCylinder_extension_of_mono i g (uncurry k) hSource'
  refine ⟨(B ◁ j) ≫ H, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hEndpoint, h₀]
  · rw [← Category.assoc, ← whisker_exchange, Category.assoc, hA, hk']
  · apply (nonempty_invStruct_iff_exists_coherentIso_extension _).2
    exact ⟨curry H, (curry_natural_left j H).symm⟩

-- Preserve the forward coherent edge on the entire inner two-horn.
example :
    let A : SSet.{u} := Λ[2, 1]
    let B : SSet.{u} := Δ[2]
    let i : A ⟶ B := (horn 2 1).ι
    let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge
    let h : A ⊗ (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := snd A Δ[1] ≫ j
    let g : B ⟶ coherentIso.{u} := SSet.const (j.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    ∃ H : B ⊗ (Δ[1] : SSet.{u}) ⟶ coherentIso.{u},
      SSet.ι₀ ≫ H = g ∧ (i ▷ (Δ[1] : SSet.{u})) ≫ H = h ∧
        Nonempty (Edge.mk' (yonedaEquiv (curry H))).InvStruct := by
  intro A B i j h g
  have hSource : SSet.ι₀ ≫ h = i ≫ g := by
    dsimp only [h, g, SSet.ι₀]
    rw [CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp, SSet.comp_const]
  have hEquiv : Nonempty (Edge.mk' (yonedaEquiv (curry h))).InvStruct := by
    apply (nonempty_invStruct_iff_exists_coherentIso_extension _).2
    refine ⟨curry (snd A coherentIso.{u}), ?_⟩
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd]
  exact exists_equivalenceCylinder_extension_of_mono i g h hSource hEquiv

end LeanFormalizations.Quasicategories
