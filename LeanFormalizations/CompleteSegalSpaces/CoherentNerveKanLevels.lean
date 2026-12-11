module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMatching
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidCore
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Vertical Kan levels of the coherent nerve

The vertical singular functor carries terminal objects to terminal objects
and ordinary Kan fibrations to Kan fibrations. Its equivalence-core
comparison therefore makes the singularization of every quasicategory
Kan. The weighted-limit comparison applies this fact to the simplicial
exponential at any horizontal weight, including each standard simplex.

The weights and the coherent nerve are those of Riehl–Verity E.2.1(i) and
E.2.2(ii). The argument uses the Kan equivalence core described before
Corollary 1.1.16.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

open SSet LeanFormalizations.Quasicategories

private theorem kanComplex_ordinalGroupoidSingular_of_kanComplex
    (A : SSet.{u}) [A.KanComplex] : (ordinalGroupoidSingular.obj A).KanComplex := by
  let := ordinalGroupoidAdjunction.{u}.rightAdjoint_preservesLimits
  have hTerminal : IsTerminal (ordinalGroupoidSingular.{u}.obj (⊤_ SSet.{u})) :=
    terminalIsTerminal.isTerminalObj ordinalGroupoidSingular
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal
    (ordinalGroupoidSingular.map (terminal.from A)) hTerminal).2
    (ordinalGroupoidSingular_fibration_of_fibration (p := terminal.from A))

/-- Vertical ordinal-groupoid singularization of a quasicategory is a Kan complex. -/
theorem kanComplex_ordinalGroupoidSingular_of_quasicategory
    (A : SSet.{u}) [A.Quasicategory] : (ordinalGroupoidSingular.obj A).KanComplex := by
  let : (equivalenceCore A : SSet.{u}).KanComplex := kanComplex_equivalenceCore A
  let : (ordinalGroupoidSingular.obj (equivalenceCore A : SSet.{u})).KanComplex :=
    kanComplex_ordinalGroupoidSingular_of_kanComplex _
  let e : ordinalGroupoidSingular.obj (equivalenceCore A : SSet.{u}) ≅
      ordinalGroupoidSingular.obj A := equivalenceCoreSingularIso.app A
  exact isFibrant_of_fibration e.inv

/-- Every horizontal weighted limit of the coherent nerve of a quasicategory is Kan. -/
theorem coherentNerve_weightedLimit_kanComplex (A K : SSet.{u}) [A.Quasicategory] :
    (horizontalWeightedLimit (coherentNerve.obj A) K).KanComplex := by
  let : (ordinalGroupoidSingular.obj ((ihom K).obj A)).KanComplex :=
    kanComplex_ordinalGroupoidSingular_of_quasicategory _
  exact isFibrant_of_fibration (coherentNerveWeightedLimitIso K A).hom

/-- Each horizontal level of the coherent nerve of a quasicategory is vertically Kan. -/
theorem coherentNerve_level_kanComplex (A : SSet.{u}) [A.Quasicategory] (n : ℕ) :
    ((coherentNerve.obj A).obj (op ⦋n⦌)).KanComplex := by
  let : (horizontalWeightedLimit (coherentNerve.obj A) (Δ[n] : SSet.{u})).KanComplex :=
    coherentNerve_weightedLimit_kanComplex A Δ[n]
  exact isFibrant_of_fibration (horizontalWeightedLimitStdSimplex (coherentNerve.obj A) n).inv

-- The directed walking arrow has Kan coherent nerve levels.
example : ((coherentNerve.obj (nerve (Fin 2) : SSet.{0})).obj (op ⦋1⦌)).KanComplex :=
  coherentNerve_level_kanComplex _ 1

end LeanFormalizations.CompleteSegalSpaces
