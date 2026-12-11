module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Coproducts of categorical equivalences

A diagram on a simplicial coproduct is a family of diagrams. Compatible
choices of coherent cylinders on the summands assemble into one coherent
cylinder on the coproduct, so the categorical-equivalence test can be
applied on each summand. This supplies the coproducts of attachments in
Lurie, HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- A coherent cylinder identifies its endpoints in the function-space isomorphism classes. -/
theorem functionSpaceIsoClass_eq_of_coherentCylinder {A Q : SSet.{u}} [Q.Quasicategory]
    {f g : A ⟶ Q} (H : A ⊗ coherentIso.{u} ⟶ Q)
    (h₀ : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = f)
    (h₁ : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = g) :
    functionSpaceIsoClass f = functionSpaceIsoClass g := by
  let k := curry H
  have endpoint (i : coherentIso.{u} _⦋0⦌) (a : A ⟶ Q)
      (ha : lift (𝟙 A) (SSet.const i) ≫ H = a) :
      k.app (op ⦋0⦌) i = functionSpaceVertexEquiv A Q a := by
    let vi : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const i
    have chart : vi ≫ k = functionSpaceDiagramPoint a := by
      apply uncurry_injective
      rw [uncurry_natural_left, show uncurry k = H from uncurry_curry H]
      have hpoint := uncurry_functionSpaceDiagramPoint a (Δ[0] : SSet.{u})
      rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _
        from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hpoint
      rw [hpoint]
      have hs : A ◁ vi = fst A Δ[0] ≫ lift (𝟙 A) (SSet.const i) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [vi, SSet.comp_const]
      rw [hs, Category.assoc, ha]
    simpa only [vi, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
      congrArg (SSet.yonedaEquiv (n := ⦋0⦌) (X := (ihom A).obj Q)) chart
  have e₀ := endpoint coherentIso.x₀ f h₀
  have e₁ := endpoint coherentIso.x₁ g h₁
  apply Quotient.sound
  change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv A Q f) ≅
    HomotopyCategory.mk (functionSpaceVertexEquiv A Q g))
  rw [← e₀, ← e₁]
  let e := coherentIso.hom.map k
  let inv := coherentIso.invStructHom.map k
  refine ⟨⟨HomotopyCategory.homMk e, HomotopyCategory.homMk inv.inv, ?_, ?_⟩⟩
  · simpa using HomotopyCategory.homMk_comp_homMk inv.homInvId
  · simpa using HomotopyCategory.homMk_comp_homMk inv.invHomId

private theorem functionSpaceIsoClass_eq_of_sigma_restriction {I : Type u} (A : I → SSet.{u})
    {Q : SSet.{u}} [Q.Quasicategory] {f g : ∐ A ⟶ Q}
    (h : ∀ i, functionSpaceIsoClass (Sigma.ι A i ≫ f) = functionSpaceIsoClass (Sigma.ι A i ≫ g)) :
    functionSpaceIsoClass f = functionSpaceIsoClass g := by
  classical
  choose H h₀ h₁ using fun i ↦ exists_coherentCylinder_of_functionSpaceIsoClass_eq (h i)
  let s : Cocone (Discrete.functor A ⋙ tensorRight coherentIso.{u}) :=
    { pt := Q
      ι := Discrete.natTrans fun i ↦ H i.as }
  let hs := isColimitOfPreserves (tensorRight coherentIso.{u})
    (colimit.isColimit (Discrete.functor A))
  let L := hs.desc s
  have hL (i : I) : (Sigma.ι A i ▷ coherentIso.{u}) ≫ L = H i := hs.fac s ⟨i⟩
  have endpoint (v : coherentIso.{u} _⦋0⦌) (a : ∐ A ⟶ Q)
      (ha : ∀ i, lift (𝟙 (A i)) (SSet.const v) ≫ H i = Sigma.ι A i ≫ a) :
      lift (𝟙 (∐ A)) (SSet.const v) ≫ L = a := by
    apply Sigma.hom_ext
    intro i
    have e : Sigma.ι A i ≫ lift (𝟙 (∐ A)) (SSet.const v) =
        lift (𝟙 (A i)) (SSet.const v) ≫ (Sigma.ι A i ▷ coherentIso.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, e, Category.assoc, hL, ha]
  exact functionSpaceIsoClass_eq_of_coherentCylinder L
    (endpoint _ _ h₀) (endpoint _ _ h₁)

end LeanFormalizations.Quasicategories

namespace SSet

open LeanFormalizations.Quasicategories

/-- The actual coproduct map of a small family of categorical equivalences
of simplicial sets is a categorical equivalence. -/
theorem categoricalEquivalences_sigmaMap {I : Type u} {A B : I → SSet.{u}}
    (f : ∀ i, A i ⟶ B i) (hf : ∀ i, categoricalEquivalences (f i)) :
    categoricalEquivalences (Limits.Sigma.map f) := by
  classical
  intro Q _
  let E := hoFunctor ⋙ isomorphismClasses
  constructor
  · intro a b hab
    obtain ⟨r, rfl⟩ := functionSpaceIsoClass_surjective (∐ B) Q a
    obtain ⟨s, rfl⟩ := functionSpaceIsoClass_surjective (∐ B) Q b
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass] at hab
    apply functionSpaceIsoClass_eq_of_sigma_restriction B
    intro i
    apply (hf i Q).1
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass]
    have hi := congrArg (E.map ((pre (Sigma.ι A i)).app Q)) hab
    simpa only [E, pre_functionSpaceIsoClass, ← Category.assoc, Limits.Sigma.ι_map] using hi
  · intro a
    obtain ⟨r, rfl⟩ := functionSpaceIsoClass_surjective (∐ A) Q a
    have ev (i : I) : ∃ s : B i ⟶ Q,
        functionSpaceIsoClass (f i ≫ s) = functionSpaceIsoClass (Sigma.ι A i ≫ r) := by
      obtain ⟨b, hb⟩ := (hf i Q).2 (functionSpaceIsoClass (Sigma.ι A i ≫ r))
      obtain ⟨s, rfl⟩ := functionSpaceIsoClass_surjective (B i) Q b
      exact ⟨s, (pre_functionSpaceIsoClass _ _).symm.trans hb⟩
    choose s hs using ev
    refine ⟨functionSpaceIsoClass (Sigma.desc s), ?_⟩
    rw [pre_functionSpaceIsoClass]
    apply functionSpaceIsoClass_eq_of_sigma_restriction A
    intro i
    rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]
    exact hs i

end SSet
