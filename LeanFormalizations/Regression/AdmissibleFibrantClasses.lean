import LeanFormalizations

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories
noncomputable section

local instance : ModelCategory SSet.{0} := KanQuillen.model

private abbrev base : SSet.{0} := Δ[1]
private noncomputable abbrev projection : base ⊗ coherentIso ⟶ base :=
  fst base coherentIso

-- The two total objects are related by the actual cylinder projection.
-- The original base maps are that projection and the identity on Δ[1].
example (F : MorphismProperty SSet.{0}) (hF : F ≤ fibrations SSet.{0})
    (htF : trivialFibrations SSet.{0} ≤ F) [F.IsStableUnderRetracts]
    [F.IsStableUnderComposition] : F projection ↔ F (𝟙 base) := by
  have hC : cofibrations SSet.{0} = monomorphisms SSet.{0} := rfl
  have hp : trivialFibrations SSet.{0} projection := by
    rw [← cofibrations_rlp, hC]
    exact coherentIso.rlp_cylinder_fst base
  let : Fibration projection := ((mem_trivialFibrations_iff _).1 hp).1
  let : WeakEquivalence projection := ((mem_trivialFibrations_iff _).1 hp).2
  exact fibrationClass_mem_iff_of_weakEquivalence_over (I := SimplexCategory)
    hC F hF htF projection (𝟙 base) projection (Category.comp_id _)

end

end LeanFormalizations.Quasicategories
