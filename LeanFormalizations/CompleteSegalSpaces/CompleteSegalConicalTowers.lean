module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalConicalPullbacks
public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalTowers

import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Conical limits of countable complete Segal towers

The inclusion of complete Segal spaces creates the limit of any
countable inverse tower whose successor maps are Reedy fibrations.
Every simplicial representable preserves the created limit, so the
limit is conical in the zero-row enrichment. Its projection to stage
zero is Reedy. This supplies the tower clause in Riehl–Verity,
*Elements of ∞-Category Theory*, Definition 1.2.1 and E.2.2.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Enriched Limits Opposite
open scoped LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The complete Segal space inclusion creates limits of countable
towers whose successor maps are Reedy fibrations. -/
@[instance_reducible]
noncomputable def createsLimitReedyTower (F : ℕᵒᵖ ⥤ CompleteSegalSpace.{u})
    (h : ∀ n, IsReedyFibration (F.map (homOfLE (Nat.le_succ n)).op).hom) :
    CreatesLimit F (ObjectProperty.ι IsCompleteSegalSpaceSpec) := by
  let G := F ⋙ ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  exact createsLimitFullSubcategoryInclusion F
    (isCompleteSegalSpaceSpec_of_reedyTower (limit.isLimit G) h
      (fun n ↦ (F.obj (op n)).property))

/-- In the complete Segal space category, the actual limit projection to
stage zero of a countable Reedy tower is a Reedy fibration. -/
theorem isReedyFibration_limitπ_zero_of_reedyTower (F : ℕᵒᵖ ⥤ CompleteSegalSpace.{u})
    [HasLimit F] (h : ∀ n, IsReedyFibration (F.map (homOfLE (Nat.le_succ n)).op).hom) :
    IsReedyFibration (limit.π F (op 0)).hom := by
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  let := createsLimitReedyTower F h
  exact isReedyFibration_towerProjection (isLimitOfPreserves I (limit.isLimit F)) h

/-- Countable Reedy towers of complete Segal spaces have conical limits
in the native zero-row enrichment. -/
theorem hasConicalLimitReedyTower (F : ℕᵒᵖ ⥤ CompleteSegalSpace.{u})
    (h : ∀ n, IsReedyFibration (F.map (homOfLE (Nat.le_succ n)).op).hom) :
    HasConicalLimit SSet.{u} F := by
  let := createsLimitReedyTower F h
  exact
    { toHasLimit := hasLimit_of_created F (ObjectProperty.ι IsCompleteSegalSpaceSpec)
      preservesLimit_eCoyoneda A := completeSegalSpace_preservesLimit_eCoyoneda F A }

private theorem conicalTowerExampleProjection :
    SSet.quasicategoryIsofibrations (prod.snd : nerve (Fin 3) ⨯ nerve (Fin 2) ⟶ nerve (Fin 2)) :=
  SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
    (SSet.quasicategoryIsofibrations_terminal_from (nerve (Fin 3)))

private noncomputable def conicalTowerExampleStage : ℕ → SSet.QCat.{0}
  | 0 => ⟨nerve (Fin 2), inferInstance⟩
  | _ + 1 =>
    let p : nerve (Fin 3) ⨯ nerve (Fin 2) ⟶ nerve (Fin 2) := prod.snd
    let : SSet.InnerFibration p :=
      ((SSet.quasicategoryIsofibrations_iff p).1 conicalTowerExampleProjection).1
    ⟨_, SSet.quasicategory_of_innerFibration p⟩

private noncomputable def conicalTowerExampleTransition (n : ℕ) :
    conicalTowerExampleStage (n + 1) ⟶ conicalTowerExampleStage n :=
  match n with
  | 0 => ObjectProperty.homMk prod.snd
  | _ + 1 => 𝟙 _

private noncomputable def conicalTowerExample : ℕᵒᵖ ⥤ CompleteSegalSpace.{0} :=
  (Functor.ofSequence (X := fun n ↦ op (conicalTowerExampleStage n))
    (fun n ↦ (conicalTowerExampleTransition n).op)).leftOp ⋙ coherentNerveOnQCat

-- Forget a directed triangle factor over the walking arrow at the first
-- transition, and test the limit with a nonterminal simplicial representable.
set_option backward.isDefEq.respectTransparency false in
example :
    let A := coherentNerveOnQCat.obj (⟨nerve (Fin 4), inferInstance⟩ : SSet.QCat.{0})
    ∃ h : HasConicalLimit SSet.{0} conicalTowerExample,
      letI : HasLimit conicalTowerExample := h.toHasLimit
      IsReedyFibration (limit.π conicalTowerExample (op 0)).hom ∧
        Nonempty (IsLimit ((ObjectProperty.ι IsCompleteSegalSpaceSpec).mapCone (limit.cone conicalTowerExample))) ∧
        Nonempty (IsLimit ((eCoyoneda SSet.{0} A).mapCone (limit.cone conicalTowerExample))) := by
  intro A
  have ht (n : ℕ) : SSet.quasicategoryIsofibrations (conicalTowerExampleTransition n).hom := by
    cases n with
    | zero => exact conicalTowerExampleProjection
    | succ n => exact SSet.quasicategoryIsofibrations.id_mem _
  have h (n : ℕ) :
      IsReedyFibration (conicalTowerExample.map (homOfLE (Nat.le_succ n)).op).hom := by
    change IsReedyFibration (coherentNerveOnQCat.map
      (((Functor.ofSequence (fun m ↦ (conicalTowerExampleTransition m).op)).map
        (homOfLE (Nat.le_succ n))).unop)).hom
    rw [Functor.ofSequence_map_homOfLE_succ]
    change IsReedyFibration (coherentNerve.map (conicalTowerExampleTransition n).hom)
    let : SSet.Quasicategory (conicalTowerExampleStage n).obj := (conicalTowerExampleStage n).property
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations (ht n)
  let H := hasConicalLimitReedyTower conicalTowerExample h
  let : HasConicalLimit SSet.{0} conicalTowerExample := H
  let := createsLimitReedyTower conicalTowerExample h
  exact ⟨H, isReedyFibration_limitπ_zero_of_reedyTower conicalTowerExample h,
    ⟨isLimitOfPreserves (ObjectProperty.ι IsCompleteSegalSpaceSpec) (limit.isLimit conicalTowerExample)⟩,
    ⟨isLimitOfPreserves (eCoyoneda SSet.{0} A) (limit.isLimit conicalTowerExample)⟩⟩

end LeanFormalizations.CompleteSegalSpaces
