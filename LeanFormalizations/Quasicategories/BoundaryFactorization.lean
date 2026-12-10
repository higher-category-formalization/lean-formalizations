module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.SmallObject.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Small object factorization along simplicial boundaries

The boundary inclusions have finitely presentable domains. Applying the small object
argument factors any simplicial map into a monomorphism and a map that lifts against
all monomorphisms. This factorization does not require a simplicial model structure.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped Simplicial

universe u

namespace SSet

open modelCategoryQuillen (I I_le_monomorphisms)

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

instance boundary_isCardinalForSmallObjectArgument :
    IsCardinalForSmallObjectArgument I.{u} Cardinal.aleph0.{u} where
  isSmall := by
    unfold I
    exact isSmall_ofHoms.{u} _
  preservesColimit {A B X Y} i hi f hf := by
    obtain ⟨n⟩ := hi
    have : IsFinitelyPresentable.{u} (∂Δ[n] : SSet.{u}) := inferInstance
    infer_instance

instance boundary_hasSmallObjectArgument : HasSmallObjectArgument.{u} I.{u} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- Left lifting against the maps lifting against all boundaries characterizes monomorphisms. -/
theorem boundary_rlp_llp_eq_monomorphisms : I.{u}.rlp.llp = monomorphisms SSet.{u} := by
  apply le_antisymm
  · rw [llp_rlp_of_hasSmallObjectArgument]
    exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr
      (pushouts_le_iff.mpr (coproducts_le_iff.mpr I_le_monomorphisms)))
  · rw [← rlp_monomorphisms]
    exact fun _ _ f hf ↦ le_llp_rlp _ f hf

/-- The boundary small object argument gives a functorial mono–trivial fibration factorization. -/
instance hasFunctorialFactorization_monomorphisms_rlp :
    HasFunctorialFactorization (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp := by
  rw [rlp_monomorphisms, ← boundary_rlp_llp_eq_monomorphisms]
  infer_instance

end SSet
