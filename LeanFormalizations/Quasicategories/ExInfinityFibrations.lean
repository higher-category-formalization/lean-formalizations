module

public import LeanFormalizations.Quasicategories.KanQuillenCriterion
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-! The sequential extension functor preserves trivial fibrations
(Cisinski 3.1.23). Its preservation of Kan fibrations is already the
arbitrary-map theorem `fibration_exInfinity_map`. -/

public section

open CategoryTheory MorphismProperty HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- The actual sequential extension preserves maps lifting against every
simplicial monomorphism (trivial Kan fibrations). -/
theorem rlp_monomorphisms_exInfinity_map {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : (monomorphisms SSet.{u}).rlp p) :
    (monomorphisms SSet.{u}).rlp (exInfinity.map p) := by
  let : Fibration p := (SSet.modelCategoryQuillen.fibration_iff p).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hp)
  let : Fibration (exInfinity.map p) := fibration_exInfinity_map p
  exact (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration _).2
    ((isIso_toKanHomotopyCategory_map_exInfinity_map_iff p).2
      ((rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration p).1 hp))

end LeanFormalizations.Quasicategories
