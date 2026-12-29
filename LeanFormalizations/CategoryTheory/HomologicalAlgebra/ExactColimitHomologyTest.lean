module

import LeanFormalizations.CategoryTheory.HomologicalAlgebra.ExactColimitHomology
import Mathlib.Algebra.Category.Grp.AB

open CategoryTheory Limits LeanFormalizations.HomologicalAlgebra

-- Homology commutes with the colimit of a varying sequence of short complexes of groups.
example (K : ℕ ⥤ ShortComplex AddCommGrpCat.{0}) :
    IsIso (colimit.post K (ShortComplex.homologyFunctor AddCommGrpCat.{0})) := by
  have := shortComplexHomology_preservesExactColimits AddCommGrpCat.{0} ℕ
  infer_instance
