module

public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
public import Mathlib.CategoryTheory.Limits.FullSubcategory

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Countable towers of coherent isofibrations

By dualizing lifting for sequential compositions, the projection of an
inverse sequence to its first stage inherits the right lifting property of
the successor maps. Thus an inverse tower of coherent isofibrations over a
quasicategory has a quasicategory as its limit. This supplies the ordinary
tower limits of Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.1.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite

universe u v

namespace LeanFormalizations.InfinityCosmos

/-- A fixed left map lifts against the limit projection to stage zero
if it lifts against every successor map in a countable inverse tower. -/
theorem towerProjection_hasLiftingProperty {C : Type u} [Category.{v} C]
    {X Y : C} {i : X ⟶ Y} {F : ℕᵒᵖ ⥤ C} {c : Cone F} (hc : IsLimit c)
    (h : ∀ n, HasLiftingProperty i (F.map (homOfLE (Nat.le_succ n)).op)) :
    HasLiftingProperty i (c.π.app (op 0)) := by
  have liftOp : HasLiftingProperty ((coconeRightOpOfCone c).ι.app (⊥ : ℕ)) i.op :=
    HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot
      (hc := isColimitCoconeRightOpOfCone F hc) (fun n _ ↦ (h n).op)
  exact liftOp.unop

end LeanFormalizations.InfinityCosmos

namespace SSet

open LeanFormalizations.InfinityCosmos

/-- The limiting projection to stage zero retains both coherent-isofibration
lifting properties from the successive transition maps. -/
theorem quasicategoryIsofibrations_towerProjection {F : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone F}
    (hc : IsLimit c) (h : ∀ n, quasicategoryIsofibrations (F.map (homOfLE (Nat.le_succ n)).op)) :
    quasicategoryIsofibrations (c.π.app (op 0)) := by
  have lifts (n : ℕ) := (quasicategoryIsofibrations_iff _).1 (h n)
  refine (quasicategoryIsofibrations_iff _).2 ⟨?_, ?_⟩
  · rw [innerFibration_iff]
    intro X Y i hi
    exact towerProjection_hasLiftingProperty hc
      (fun n ↦ (innerFibration_iff _).1 (lifts n).1 i hi)
  · exact towerProjection_hasLiftingProperty hc (fun n ↦ (lifts n).2)

/-- A limit of a tower of coherent isofibrations over a quasicategory
is a quasicategory. -/
theorem quasicategory_of_isoFibrationTower {F : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone F}
    [Quasicategory (F.obj (op 0))] (hc : IsLimit c)
    (h : ∀ n, quasicategoryIsofibrations (F.map (homOfLE (Nat.le_succ n)).op)) :
    Quasicategory c.pt := by
  let : InnerFibration (c.π.app (op 0)) :=
    ((quasicategoryIsofibrations_iff _).1 (quasicategoryIsofibrations_towerProjection hc h)).1
  exact quasicategory_of_innerFibration (c.π.app (op 0))

/-- The quasicategory inclusion creates the limit of a countable tower
whose transition maps are coherent isofibrations. -/
@[instance_reducible]
noncomputable def QCat.createsLimitIsofibrationTower (F : ℕᵒᵖ ⥤ QCat.{u})
    (h : ∀ n, quasicategoryIsofibrations ((ObjectProperty.ι Quasicategory).map
      (F.map (homOfLE (Nat.le_succ n)).op))) :
    CreatesLimit F (ObjectProperty.ι Quasicategory) := by
  let G : ℕᵒᵖ ⥤ SSet.{u} := F ⋙ ObjectProperty.ι Quasicategory
  let : Quasicategory (G.obj (op 0)) := (F.obj (op 0)).property
  exact createsLimitFullSubcategoryInclusion F
    (quasicategory_of_isoFibrationTower (limit.isLimit G) h)

private noncomputable def exampleStage : ℕ → SSet.{0}
  | 0 => ⊤_ SSet
  | _ + 1 => coherentIso

private noncomputable def exampleTransition (n : ℕ) : exampleStage (n + 1) ⟶ exampleStage n :=
  match n with
  | 0 => terminal.from coherentIso
  | _ + 1 => 𝟙 coherentIso

private noncomputable def exampleTower : ℕᵒᵖ ⥤ SSet.{0} :=
  (Functor.ofSequence (X := fun n ↦ op (exampleStage n))
    (fun n ↦ (exampleTransition n).op)).leftOp

-- The first step identifies the two distinct vertices of the coherent interval.
example : Quasicategory (limit exampleTower) ∧
    quasicategoryIsofibrations (limit.π exampleTower (op 0)) := by
  have h (n : ℕ) : quasicategoryIsofibrations
      (exampleTower.map (homOfLE (Nat.le_succ n)).op) := by
    change quasicategoryIsofibrations
      (((Functor.ofSequence (fun n ↦ (exampleTransition n).op)).map
        (homOfLE (Nat.le_succ n))).unop)
    rw [Functor.ofSequence_map_homOfLE_succ]
    change quasicategoryIsofibrations (exampleTransition n)
    cases n with
    | zero => exact quasicategoryIsofibrations_terminal_from coherentIso.{0}
    | succ n => exact quasicategoryIsofibrations.id_mem coherentIso.{0}
  let : Quasicategory (exampleTower.obj (op 0)) := by
    change Quasicategory (⊤_ SSet.{0})
    have : IsIso (terminal.from (⊤_ SSet.{0})) :=
      isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
    exact (quasicategory_iff_innerFibration _).2 ((innerFibration_iff _).2
      (innerFibrations.of_isIso _))
  exact ⟨quasicategory_of_isoFibrationTower (limit.isLimit _) h,
    quasicategoryIsofibrations_towerProjection (limit.isLimit _) h⟩

end SSet
