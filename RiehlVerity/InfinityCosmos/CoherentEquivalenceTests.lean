module

import RiehlVerity.InfinityCosmos.CoherentEquivalence
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The specified inverse at all probes and on the two model comparisons
-/

open CategoryTheory Limits SimplicialCategory SSet MonoidalClosed
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.CoherentEquivalenceTests

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) {A B : C}

example {f : A ⟶ B} {g : B ⟶ A} (η : 𝟙 (of A) ≅ ofHom f ≫ ofHom g)
    (ε : ofHom g ≫ ofHom f ≅ 𝟙 (of B)) (X : C) :
    let F := eCoyoneda SSet.{v} X
    ∃ (a : sHom X A ⟶ (ihom coherentIso).obj (sHom X A))
      (b : sHom X B ⟶ (ihom coherentIso).obj (sHom X B)),
      a ≫ coherentIsoEvaluation _ coherentIso.x₀ = 𝟙 _ ∧
      a ≫ coherentIsoEvaluation _ coherentIso.x₁ = F.map f ≫ F.map g ∧
      b ≫ coherentIsoEvaluation _ coherentIso.x₀ = F.map g ≫ F.map f ∧
      b ≫ coherentIsoEvaluation _ coherentIso.x₁ = 𝟙 _ :=
  K.coherentInverse_at_probe (K.coherentInverse_of_isos η ε) X

-- Actual chosen comparison at X, with no assertion of naturality in X.
open CompleteSegalSpaces in
example (X : CompleteSegalSpace.{v}) :
    ∃ g, completeSegalSpaceInfinityCosmos.CoherentInverse (coherentNerveRowZeroComparison X) g :=
  (completeSegalSpaceInfinityCosmos.equivalence_criteria _).2.mp
    (isRepresentableEquivalence_coherentNerveRowZeroComparison X)

-- On the quasicategory side use the specified strict inverse.
example (A : QCat.{v}) :
    let e := CompleteSegalSpaces.coherentNerveOnQCatCompRowZeroIso.app A
    quasicategoryInfinityCosmos.CoherentInverse e.hom e.inv := by
  intro e
  apply quasicategoryInfinityCosmos.coherentInverse_of_isos
  · exact eqToIso e.hom_inv_id.symm
  · exact eqToIso e.inv_hom_id

-- The source inclusion is an equivalence without a strict section.
example :
    let A : QCat.{0} := ⟨Δ[0], (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).mpr
      ⟨innerFibrations.of_isIso _⟩⟩
    let B : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let i : A ⟶ B := ObjectProperty.homMk coherentIso.sourceInclusion
    ∃ g : B ⟶ A, quasicategoryInfinityCosmos.CoherentInverse i g ∧ g ≫ i ≠ 𝟙 B := by
  intro A B i
  obtain ⟨g, h⟩ := (quasicategoryInfinityCosmos.equivalence_criteria i).2.mp
    ((QCat.categoricalEquivalences_iff_representable i).mp
      coherentIso.categoricalEquivalence_sourceInclusion)
  refine ⟨g, h, fun e ↦ ?_⟩
  have hsec : g.hom ≫ coherentIso.sourceInclusion.{0} = 𝟙 coherentIso :=
    congrArg (fun f : B ⟶ B ↦ f.hom) e
  rw [coherentIso.sourceInclusion_eq_const, SSet.comp_const] at hsec
  have he := congrArg (fun f : coherentIso.{0} ⟶ coherentIso ↦
    f.app (Opposite.op ⦋0⦌) coherentIso.x₁) hsec
  change coherentIso.x₀.{0} = coherentIso.x₁ at he
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) he)

end LeanFormalizations.InfinityCosmos.CoherentEquivalenceTests
