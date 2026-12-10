module

public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
public import Mathlib.CategoryTheory.Limits.FullSubcategory

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pullbacks along coherent isofibrations of quasicategories

The coherent lifting class is stable under base change. Its inner-fibration
part then gives the horn fillers at the apex over a quasicategory. The
full-subcategory inclusion creates these pullbacks, as in Riehl–Verity,
*Elements of ∞-Category Theory*, Definition 1.2.1 and Proposition 1.2.10.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe u

namespace SSet

/-- Pulling back a coherent isofibration over a quasicategory gives a
coherent isofibration whose domain is a quasicategory. -/
theorem quasicategory_and_isofibration_of_isPullback
    {P X Y Z : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y} {p : X ⟶ Z} {g : Y ⟶ Z}
    [Quasicategory Y] (sq : IsPullback a b p g) (hp : quasicategoryIsofibrations p) :
    Quasicategory P ∧ quasicategoryIsofibrations b := by
  have hb := quasicategoryIsofibrations.of_isPullback sq hp
  let : InnerFibration b := ((quasicategoryIsofibrations_iff b).1 hb).1
  exact ⟨quasicategory_of_innerFibration b, hb⟩

/-- The inclusion into simplicial sets creates a quasicategory pullback
when the first leg satisfies the coherent-isofibration criterion. -/
@[instance_reducible]
noncomputable def QCat.createsPullbackOfIsofibration {X Y Z : QCat.{u}}
    (p : X ⟶ Z) (g : Y ⟶ Z)
    (hp : quasicategoryIsofibrations ((ObjectProperty.ι Quasicategory).map p)) :
    CreatesLimit (cospan p g) (ObjectProperty.ι Quasicategory) := by
  let F : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
  let : Quasicategory (F.obj Y) := Y.property
  refine createsLimitFullSubcategoryInclusion' (cospan p g)
    ((IsLimit.postcomposeInvEquiv (cospanCompIso F p g) (limit.cone _)).symm
      (limit.isLimit (cospan (F.map p) (F.map g)))) ?_
  exact (quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback (F.map p) (F.map g)) hp).1

-- Pull back the coherent interval over the point along the walking arrow.
example :
    Quasicategory (pullback (terminal.from coherentIso.{0}) (terminal.from (nerve (Fin 2)))) ∧
      quasicategoryIsofibrations (pullback.snd (terminal.from coherentIso.{0})
        (terminal.from (nerve (Fin 2)))) :=
  quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
    (quasicategoryIsofibrations_terminal_from _)

end SSet
