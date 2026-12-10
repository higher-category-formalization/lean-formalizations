module

public import LeanFormalizations.InfinityCosmos.QuasicategoryEnrichedLimits
public import LeanFormalizations.InfinityCosmos.QuasicategoryProducts
public import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
public import LeanFormalizations.InfinityCosmos.QuasicategoryTowers
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalPullbacks
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Conical limits of quasicategories

The limits created by the inclusion into simplicial sets are conical.
This gives the products (including a terminal object), pullbacks along
coherent isofibrations, and limits of countable coherent-isofibration towers
in Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.1(i).
-/

public section

open CategoryTheory CategoryTheory.Enriched CategoryTheory.Limits Opposite

universe u v w

namespace SSet.QCat

/-- When the inclusion creates a limit that exists in simplicial sets, that
limit is conical for the simplicial enrichment of quasicategories. -/
theorem hasConicalLimitOfCreated {J : Type v} [Category.{w} J]
    (F : J ⥤ QCat.{u}) [HasLimit (F ⋙ ObjectProperty.ι Quasicategory)]
    [CreatesLimit F (ObjectProperty.ι Quasicategory)] : HasConicalLimit SSet.{u} F where
  toHasLimit := hasLimit_of_created F (ObjectProperty.ι Quasicategory)
  preservesLimit_eCoyoneda A := preservesLimit_sHomFunctor F A

/-- Small products of quasicategories are conical, including the empty product. -/
instance hasConicalLimitsOfShapeDiscrete (J : Type v) [HasLimitsOfShape (Discrete J) SSet.{u}] :
    HasConicalLimitsOfShape (Discrete J) SSet.{u} QCat.{u} where
  hasConicalLimit F := hasConicalLimitOfCreated F

/-- Pullbacks of a coherent isofibration of quasicategories are conical. -/
theorem hasConicalPullbackOfIsofibration {X Y Z : QCat.{u}} (p : X ⟶ Z) (g : Y ⟶ Z)
    (hp : quasicategoryIsofibrations ((ObjectProperty.ι Quasicategory).map p)) :
    HasConicalPullback SSet.{u} p g := by
  let ι : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
  let : HasLimit (cospan p g ⋙ ι) := hasLimit_of_iso (cospanCompIso ι p g).symm
  let := createsPullbackOfIsofibration p g hp
  exact hasConicalLimitOfCreated (cospan p g)

/-- Inverse limits of countable towers of coherent isofibrations are conical. -/
theorem hasConicalLimitIsofibrationTower (F : ℕᵒᵖ ⥤ QCat.{u})
    (h : ∀ n, quasicategoryIsofibrations ((ObjectProperty.ι Quasicategory).map
      (F.map (homOfLE (Nat.le_succ n)).op))) :
    HasConicalLimit SSet.{u} F := by
  let := createsLimitIsofibrationTower F h
  exact hasConicalLimitOfCreated F

example : HasConicalTerminal SSet.{u} QCat.{u} := inferInstance

example : HasConicalProduct SSet.{0}
    (fun _ : Fin 2 ↦ (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0})) := inferInstance

end SSet.QCat
