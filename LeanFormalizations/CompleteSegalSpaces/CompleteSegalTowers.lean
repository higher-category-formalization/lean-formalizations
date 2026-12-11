module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
public import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
public import LeanFormalizations.InfinityCosmos.QuasicategoryTowers

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Countable Reedy towers of complete Segal spaces

The stage-zero projection of an ambient limiting cone inherits
the exterior lifting tests of the successor maps. Transferring this
to the relative weighted restrictions gives the Kan, Segal and Rezk
tests at the limit. This gives the ambient limit closure required
in Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.1,
E.1.1 and E.2.2.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.InfinityCosmos

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {F : ℕᵒᵖ ⥤ BisimplicialSet.{u}} {c : Cone F}

/-- The actual limiting projection to stage zero of a countable tower
of Reedy fibrations is a Reedy fibration. -/
theorem isReedyFibration_towerProjection (hc : IsLimit c)
    (h : ∀ n, IsReedyFibration (F.map (homOfLE (Nat.le_succ n)).op)) :
    IsReedyFibration (c.π.app (op 0)) := by
  apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).2
  intro A B i hi
  exact towerProjection_hasLiftingProperty hc fun n ↦
    (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).1 (h n) i hi

private theorem relativeHorizontalRestriction_rlp_towerProjection
    (hc : IsLimit c) (J : MorphismProperty SSet.{u}) {K L : SSet.{u}} (i : K ⟶ L)
    (h : ∀ n, J.rlp (relativeHorizontalRestriction (F.map (homOfLE (Nat.le_succ n)).op) i)) :
    J.rlp (relativeHorizontalRestriction (c.π.app (op 0)) i) := by
  intro A B j hj
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct i j _).2
  exact towerProjection_hasLiftingProperty hc fun n ↦
    (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct i j _).1 (h n j hj)

/-- The actual ambient limit of a countable tower of complete Segal
spaces with Reedy-fibration successor maps is a complete Segal space. -/
theorem isCompleteSegalSpaceSpec_of_reedyTower (hc : IsLimit c)
    (h : ∀ n, IsReedyFibration (F.map (homOfLE (Nat.le_succ n)).op))
    (hF : ∀ n, IsCompleteSegalSpaceSpec (F.obj (op n))) :
    IsCompleteSegalSpaceSpec c.pt := by
  have hReedy := isReedyFibrant_of_isReedyFibration (isReedyFibration_towerProjection hc h) (hF 0).1.1
  refine ⟨⟨hReedy, ?_⟩, ?_⟩
  · intro n i h₀ h₁
    rw [← SSet.rlp_monomorphisms]
    apply horizontalRestriction_rlp_of_relative _ _
    · apply relativeHorizontalRestriction_rlp_towerProjection hc
      intro m
      exact relativeHorizontalRestriction_innerHorn_rlp_monomorphisms (h m)
        (hF (m + 1)).1 (hF m).1 n i h₀ h₁
    · rw [SSet.rlp_monomorphisms]
      exact (hF 0).1.2 n i h₀ h₁
  · change SSet.modelCategoryQuillen.I.rlp (horizontalRestriction c.pt SSet.coherentIso.sourceInclusion)
    rw [← SSet.rlp_monomorphisms]
    apply horizontalRestriction_rlp_of_relative _ _
    · apply relativeHorizontalRestriction_rlp_towerProjection hc
      intro m
      exact relativeHorizontalRestriction_coherentSource_rlp_monomorphisms (h m) (hF (m + 1)) (hF m)
    · rw [SSet.rlp_monomorphisms]
      exact (hF 0).2

private noncomputable def towerExampleStage : ℕ → SSet.{0}
  | 0 => nerve (Fin 3)
  | _ + 1 => SSet.coherentIso ⨯ nerve (Fin 3)

private noncomputable def towerExampleTransition (n : ℕ) :
    towerExampleStage (n + 1) ⟶ towerExampleStage n :=
  match n with
  | 0 => prod.snd
  | _ + 1 => 𝟙 _

private noncomputable def towerExample : ℕᵒᵖ ⥤ BisimplicialSet.{0} :=
  (Functor.ofSequence (X := fun n ↦ op (towerExampleStage n))
    (fun n ↦ (towerExampleTransition n).op)).leftOp ⋙ coherentNerve

-- The first transition forgets a walking-isomorphism factor over the
-- directed two-simplex. Test the actual limit projection and its apex.
set_option backward.isDefEq.respectTransparency false in
example :
    Fibration (relativeMatchingMap (limit.π towerExample (op 0)) 1) ∧
      HasLiftingProperty (SSet.boundary 1).ι
        (horizontalRestriction (limit towerExample) (SSet.horn 2 (1 : Fin 3)).ι) ∧
      HasLiftingProperty (SSet.boundary 1).ι
        (horizontalRestriction (limit towerExample) SSet.coherentIso.sourceInclusion) := by
  have hproj : SSet.quasicategoryIsofibrations (towerExampleTransition 0) :=
    SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      (SSet.quasicategoryIsofibrations_terminal_from SSet.coherentIso)
  have hq (n : ℕ) : SSet.Quasicategory (towerExampleStage n) := by
    cases n with
    | zero => exact inferInstanceAs (SSet.Quasicategory (nerve (Fin 3)))
    | succ n =>
      let : SSet.Quasicategory (towerExampleStage 0) :=
        inferInstanceAs (SSet.Quasicategory (nerve (Fin 3)))
      let : SSet.InnerFibration (towerExampleTransition 0) :=
        ((SSet.quasicategoryIsofibrations_iff _).1 hproj).1
      exact SSet.quasicategory_of_innerFibration (towerExampleTransition 0)
  have ht (n : ℕ) : SSet.quasicategoryIsofibrations (towerExampleTransition n) := by
    cases n with
    | zero => exact hproj
    | succ n => exact SSet.quasicategoryIsofibrations.id_mem _
  have h (n : ℕ) : IsReedyFibration (towerExample.map (homOfLE (Nat.le_succ n)).op) := by
    change IsReedyFibration (coherentNerve.map
      (((Functor.ofSequence (fun m ↦ (towerExampleTransition m).op)).map
        (homOfLE (Nat.le_succ n))).unop))
    rw [Functor.ofSequence_map_homOfLE_succ]
    change IsReedyFibration (coherentNerve.map (towerExampleTransition n))
    let : SSet.Quasicategory (towerExampleStage n) := hq n
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations (ht n)
  have hF (n : ℕ) : IsCompleteSegalSpaceSpec (towerExample.obj (op n)) := by
    change IsCompleteSegalSpaceSpec (coherentNerve.obj (towerExampleStage n))
    let : SSet.Quasicategory (towerExampleStage n) := hq n
    exact coherentNerve_completeSegal_conditions_of_quasicategory _
  have hLimit := isCompleteSegalSpaceSpec_of_reedyTower (limit.isLimit towerExample) h hF
  exact ⟨isReedyFibration_towerProjection (limit.isLimit towerExample) h 1,
    hLimit.1.2 0 1 (by decide) (by decide) _ (SSet.modelCategoryQuillen.boundary_ι_mem_I 1),
    hLimit.2 _ (SSet.modelCategoryQuillen.boundary_ι_mem_I 1)⟩

end LeanFormalizations.CompleteSegalSpaces
