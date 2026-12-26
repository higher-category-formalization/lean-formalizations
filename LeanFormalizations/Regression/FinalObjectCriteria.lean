module

import LeanFormalizations.Quasicategories.FinalObjectCriteria
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev I : SSet.{0} := Δ[1]
private abbrev initialVertex : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev finalVertex : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

local instance : I.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  constructor
  intro n i f hi hn
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling hi hn (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

-- The terminal vertex yields a section of the literal projection whose
-- value at that vertex is the literal identity object of the slice.
example :
    ∃ s : I ⟶ _, s ≫ leftJoinExtensionsProjection (SSet.const finalVertex : Δ[0] ⟶ I) = 𝟙 I ∧
      s.app (op ⦋0⦌) finalVertex = pointOvercategoryIdentity finalVertex :=
  ((finalObjectCriteria_tfae finalVertex).out 6 5).1 isFinal_stdSimplexOne_one

-- The same categorical criterion fails for the overcategory of the other vertex.
example :
    ¬ categoricalEquivalences (leftJoinExtensionsProjection (SSet.const initialVertex : Δ[0] ⟶ I)) :=
  fun h ↦ not_isFinal_stdSimplexOne_zero (((finalObjectCriteria_tfae initialVertex).out 4 6).1 h)

end LeanFormalizations.Quasicategories
