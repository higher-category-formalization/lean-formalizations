import LeanFormalizations.Quasicategories.ExInfinityFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory MorphismProperty HomotopicalAlgebra SSet
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private def projection : I ⊗ coherentIso.{0} ⟶ I := fst _ _

example : Fibration (exInfinity.map projection) ∧
    (monomorphisms SSet.{0}).rlp (exInfinity.map projection) := by
  have hp := coherentIso.rlp_cylinder_fst I
  let : Fibration projection := (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hp)
  exact ⟨fibration_exInfinity_map projection, rlp_monomorphisms_exInfinity_map projection hp⟩

example : HasLiftingProperty (SSet.boundary.{0} 2).ι (exInfinity.map projection) :=
  rlp_monomorphisms_exInfinity_map projection (coherentIso.rlp_cylinder_fst I) _
    (monomorphisms.infer_property _)

end

end LeanFormalizations.Quasicategories
