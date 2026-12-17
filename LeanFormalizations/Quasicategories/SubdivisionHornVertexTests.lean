module

import LeanFormalizations.Quasicategories.SubdivisionHornVertex

open CategoryTheory Opposite PartialOrder SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

noncomputable section

-- Both horns of the walking edge select their own singleton.
example :
    SSet.anodyneExtensions
      (SSet.const (ComposableArrows.mk₀ (subdivisionHornSingleton 0 0)) :
        (Δ[0] : SSet.{0}) ⟶ nerve (SubdivisionHornSubsets 0 0)) :=
  anodyneExtensions_subdivisionHornSingleton 0 0

example :
    SSet.anodyneExtensions
      (SSet.const (ComposableArrows.mk₀ (subdivisionHornSingleton 0 1)) :
        (Δ[0] : SSet.{0}) ⟶ nerve (SubdivisionHornSubsets 0 1)) :=
  anodyneExtensions_subdivisionHornSingleton 0 1

private abbrev TriangleSubsets := NonemptyFiniteChains (ULift.{0} (Fin 3))

private def edge01 : TriangleSubsets where
  finset := {ULift.up 0, ULift.up 1}
  comparable a b := le_total a.val b.val

private def edge02 : TriangleSubsets where
  finset := {ULift.up 0, ULift.up 2}
  comparable a b := le_total a.val b.val

private def retainedFlag : (SimplexCategory.sd.{0}.obj ⦋2⦌) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE
    (show (subdivisionHornSingleton.{0} 1 1).val ≤ edge01 from
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

-- The flag {1} ⊂ {0,1} omits 2, so it belongs to the middle horn.
example : retainedFlag ∈ (Subcomplex.range (subdivisionHornFlagInclusion 1 1)).obj (op ⦋1⦌) :=
  (mem_range_subdivisionHornFlagInclusion_iff retainedFlag).mpr
    ⟨2, by decide, show ULift.up (2 : Fin 3) ∉ edge01.finset by decide⟩

-- The opposite edge omits only the horn index, so it does not belong.
example :
    ComposableArrows.mk₀ edge02 ∉
      (Subcomplex.range (subdivisionHornFlagInclusion 1 1)).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨j, hj, hm⟩ := (mem_range_subdivisionHornFlagInclusion_iff _).mp h
  fin_cases j
  · exact hm (show ULift.up (0 : Fin 3) ∈ edge02.finset by decide)
  · exact hj rfl
  · exact hm (show ULift.up (2 : Fin 3) ∈ edge02.finset by decide)

end

end LeanFormalizations.Quasicategories
