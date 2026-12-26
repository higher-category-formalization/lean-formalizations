import LeanFormalizations.Quasicategories.ExIterateFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Opposite MorphismProperty HomotopicalAlgebra SSet
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private def projection : I ⊗ coherentIso.{0} ⟶ I := fst _ _

example : Fibration ((exIterate 2).map projection) ∧
    (monomorphisms SSet.{0}).rlp ((exIterate 2).map projection) := by
  have hp := coherentIso.rlp_cylinder_fst I
  let : Fibration projection := (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hp)
  exact ⟨exIterate_preserves_fibration 2 projection,
    exIterate_preserves_trivial_fibration 2 projection hp⟩

example : (exSequence.map (homOfLE (Nat.le_succ 2))).app I =
    exUnit.app ((exIterate 2).obj I) :=
  exSequence_map_succ_app 2 I

example : SSet.anodyneExtensions (exInfinityUnit.app I) :=
  anodyneExtensions_exInfinityUnit I

end

end LeanFormalizations.Quasicategories
