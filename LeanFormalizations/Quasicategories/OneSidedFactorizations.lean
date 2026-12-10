module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Left and right small-object factorizations

The two one-sided pairs of HTT Remark 2.0.0.6 come from the small-object
argument for the corresponding subfamilies of ordinary horn inclusions.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet.modelCategoryQuillen (J horn_ι_mem_J)

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

private theorem hornSubfamilyHasSmallObjectArgument (W : MorphismProperty SSet.{u}) (hW : W ≤ J) :
    HasSmallObjectArgument.{u} W := by
  let intoHorns : W.toSet → J.toSet := fun a ↦ ⟨a.val, hW a.val.hom a.property⟩
  have smallFamily : IsSmall.{u} W := ⟨small_of_injective (f := intoHorns) (by
    intro a b h
    exact Subtype.ext (congrArg (fun c : J.toSet ↦ c.val) h))⟩
  have presentableDomains : IsCardinalForSmallObjectArgument W Cardinal.aleph0.{u} :=
    { preservesColimit {A B X Y} i hi f hf := by
        have domain : IsFinitelyPresentable.{u} A := by
          have horn := hW i hi
          simp only [J, iSup_iff] at horn
          obtain ⟨n, ⟨j⟩⟩ := horn
          infer_instance
        infer_instance }
  exact ⟨.aleph0, inferInstance, inferInstance, presentableDomains⟩

/-- The left horn family factors each simplicial map into a left anodyne map
followed by a left fibration, functorially in the map. -/
instance hasFunctorialFactorization_leftAnodyne_leftFibration :
    HasFunctorialFactorization leftAnodyneExtensions.{u} leftFibrations.{u} := by
  change HasFunctorialFactorization leftHornInclusions.{u}.rlp.llp leftHornInclusions.{u}.rlp
  have leftSmallObject : HasSmallObjectArgument.{u} leftHornInclusions.{u} :=
    hornSubfamilyHasSmallObjectArgument _ (fun _ _ _ ⟨i, _⟩ ↦ horn_ι_mem_J _ i)
  infer_instance

/-- The right horn family factors each simplicial map into a right anodyne map
followed by a right fibration, functorially in the map. -/
instance hasFunctorialFactorization_rightAnodyne_rightFibration :
    HasFunctorialFactorization rightAnodyneExtensions.{u} rightFibrations.{u} := by
  change HasFunctorialFactorization rightHornInclusions.{u}.rlp.llp rightHornInclusions.{u}.rlp
  have rightSmallObject : HasSmallObjectArgument.{u} rightHornInclusions.{u} :=
    hornSubfamilyHasSmallObjectArgument _ (fun _ _ _ ⟨i, _⟩ ↦ horn_ι_mem_J _ i)
  infer_instance

-- Both instances give actual factorizations of the collapse of the walking arrow.
private def collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)

example : Nonempty (MapFactorizationData leftAnodyneExtensions leftFibrations collapse.{u}) ∧
    Nonempty (MapFactorizationData rightAnodyneExtensions rightFibrations collapse.{u}) :=
  ⟨⟨factorizationData _ _ _⟩, ⟨factorizationData _ _ _⟩⟩

end LeanFormalizations.Quasicategories
