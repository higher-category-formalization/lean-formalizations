module

public import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestrictionTranspose

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# The relative Reedy test for all monomorphisms

A relative Reedy boundary test extends to all horizontal monomorphisms
by transferring the lifting problem to the transposed simplicial
spaces and using boundary generation in simplicial sets. Using an
arbitrary class of test maps gives both the Reedy and the trivial Reedy
fibration criteria of Riehl–Verity, *Elements of ∞-Category Theory*,
C.5.5 and E.2.1.
-/

@[expose] public section

open CategoryTheory Functor Opposite Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- A right lifting test against a fixed class is equivalent on the actual
relative matching maps and on the relative restrictions along all monomorphisms. -/
theorem relativeMatchingMap_rlp_iff_relativeHorizontalRestriction_mono
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) (J : MorphismProperty SSet.{u}) :
    (∀ n, J.rlp (relativeMatchingMap f n)) ↔
      ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i], J.rlp (relativeHorizontalRestriction f i) := by
  constructor
  · intro h K L i hi A B j hj
    apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose f i j).2
    suffices allMonos : (monomorphisms SSet.{u}).rlp
        (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map f) j) from allMonos i hi
    rw [SSet.rlp_monomorphisms]
    rintro P Q k ⟨n⟩
    apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose f (SSet.boundary n).ι j).1
    exact ((J.rlp.arrow_mk_iso_iff (relativeHorizontalRestrictionBoundaryArrowIso f n)).2 (h n)) j hj
  · intro h n
    exact (J.rlp.arrow_mk_iso_iff (relativeHorizontalRestrictionBoundaryArrowIso f n)).1
      (h (SSet.boundary n).ι)

/-- The relative restrictions of a Reedy fibration along horizontal
monomorphisms are Kan fibrations, and these tests characterize Reedy fibrations. -/
theorem isReedyFibration_iff_relativeHorizontalRestriction_mono
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :
    IsReedyFibration f ↔
      ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i], Fibration (relativeHorizontalRestriction f i) := by
  change (∀ n, Fibration (relativeMatchingMap f n)) ↔ _
  simp only [SSet.modelCategoryQuillen.fibration_iff]
  exact relativeMatchingMap_rlp_iff_relativeHorizontalRestriction_mono f SSet.modelCategoryQuillen.J

/-- For a trivial Reedy fibration the relative restrictions along
horizontal monomorphisms lift against every simplicial monomorphism,
and these tests characterize trivial Reedy fibrations. -/
theorem isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :
    IsReedyTrivialFibration f ↔
      ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i],
        (monomorphisms SSet.{u}).rlp (relativeHorizontalRestriction f i) :=
  relativeMatchingMap_rlp_iff_relativeHorizontalRestriction_mono f (monomorphisms SSet.{u})

-- Over the inner horn in dimension two, the two coherent-isomorphism
-- vertices give distinct source restrictions with the same image family.
set_option backward.isDefEq.respectTransparency false in
example :
    let B := (Δ[2] : SSet.{0})
    let A := SSet.coherentIso.{0} ⨯ B
    let p : A ⟶ B := Limits.prod.snd
    let f := coherentNerve.map p
    let i := (SSet.horn 2 (1 : Fin 3)).ι
    let r := relativeHorizontalRestriction f i
    let e := coherentNerveCompRowZeroIso.app A
    let a₀ : (horizontalWeightedLimit (coherentNerve.obj A) B).obj (op ⦋0⦌) :=
      Limits.prod.lift (SSet.const SSet.coherentIso.x₀) (𝟙 B) ≫ e.inv
    let a₁ : (horizontalWeightedLimit (coherentNerve.obj A) B).obj (op ⦋0⦌) :=
      Limits.prod.lift (SSet.const SSet.coherentIso.x₁) (𝟙 B) ≫ e.inv
    let fst := pullback.fst (horizontalWeightedLimitMap f _)
      (horizontalRestriction (coherentNerve.obj B) i)
    let snd := pullback.snd (horizontalWeightedLimitMap f _)
      (horizontalRestriction (coherentNerve.obj B) i)
    Fibration r ∧ HasLiftingProperty (SSet.boundary 1).ι r ∧
      (r ≫ fst).app (op ⦋0⦌) a₀ ≠ (r ≫ fst).app (op ⦋0⦌) a₁ ∧
      (r ≫ snd).app (op ⦋0⦌) a₀ = (r ≫ snd).app (op ⦋0⦌) a₁ := by
  intro B A p f i r e a₀ a₁ fst snd
  have hp : (monomorphisms SSet).rlp p :=
    (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      SSet.coherentIso.rlp_terminal_from
  have ht : IsReedyTrivialFibration f := coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms hp
  have hf : IsReedyFibration f := by
    intro n
    apply (SSet.modelCategoryQuillen.fibration_iff _).2
    intro U V j hj
    exact ht n j (SSet.modelCategoryQuillen.J_le_monomorphisms j hj)
  refine ⟨(isReedyFibration_iff_relativeHorizontalRestriction_mono f).1 hf i,
    (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono f).1 ht i _ inferInstance, ?_, ?_⟩
  · intro h
    change (relativeHorizontalRestriction f i ≫
      pullback.fst (horizontalWeightedLimitMap f _) (horizontalRestriction (coherentNerve.obj B) i)).app
        (op ⦋0⦌) a₀ =
      (relativeHorizontalRestriction f i ≫
        pullback.fst (horizontalWeightedLimitMap f _) (horizontalRestriction (coherentNerve.obj B) i)).app
          (op ⦋0⦌) a₁ at h
    rw [relativeHorizontalRestriction_fst] at h
    change i ≫ (Limits.prod.lift (SSet.const SSet.coherentIso.x₀) (𝟙 B) ≫ e.inv) =
      i ≫ (Limits.prod.lift (SSet.const SSet.coherentIso.x₁) (𝟙 B) ≫ e.inv) at h
    let q : A ⟶ SSet.coherentIso.{0} := Limits.prod.fst
    have hc := congrArg (fun k => k ≫ e.hom ≫ q) h
    simp only [Category.assoc, e.inv_hom_id_assoc] at hc
    change i ≫ Limits.prod.lift (SSet.const SSet.coherentIso.x₀) (𝟙 B) ≫ Limits.prod.fst =
      i ≫ Limits.prod.lift (SSet.const SSet.coherentIso.x₁) (𝟙 B) ≫ Limits.prod.fst at hc
    simp only [Limits.prod.lift_fst, SSet.comp_const] at hc
    have hx := ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌))
      (SSet.horn.distinguishedVertex (1 : Fin 3))
    exact Bool.false_ne_true (congrArg (fun z : SSet.coherentIso _⦋0⦌ =>
      CategoryTheory.WalkingIso.equivBool (z.obj 0)) hx)
  · change (relativeHorizontalRestriction f i ≫
      pullback.snd (horizontalWeightedLimitMap f _) (horizontalRestriction (coherentNerve.obj B) i)).app
        (op ⦋0⦌) a₀ =
      (relativeHorizontalRestriction f i ≫
        pullback.snd (horizontalWeightedLimitMap f _) (horizontalRestriction (coherentNerve.obj B) i)).app
          (op ⦋0⦌) a₁
    rw [relativeHorizontalRestriction_snd]
    change a₀ ≫ rowZero.map f = a₁ ≫ rowZero.map f
    have he : e.inv ≫ rowZero.map f = p ≫ (coherentNerveCompRowZeroIso.app B).inv :=
      (coherentNerveCompRowZeroIso.inv.naturality p).symm
    simp only [a₀, a₁, Category.assoc, he, p, Limits.prod.lift_snd_assoc]

end LeanFormalizations.CompleteSegalSpaces
