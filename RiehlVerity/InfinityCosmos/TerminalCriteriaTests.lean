module

import RiehlVerity.InfinityCosmos.TerminalCriteria
import LeanFormalizations.Quasicategories.FilteredDiagrams

/-!
# The six tests on the non-discrete edge

The component test constructs a unit at 1. The mapping-space test must
fail at 0, even though 0 has an identity arrow.
-/

open CategoryTheory Limits SSet Bicategory MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.InfinityCosmos.TerminalCriteriaTests

open HomotopyTwoCategory Quasicategories TerminalSlice

noncomputable section

private abbrev I : QCat.{0} :=
  ⟨Δ[1], (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory⟩

private abbrev x : I.obj _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev y : I.obj _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

local notation "K" => quasicategoryInfinityCosmos
local notation "v" => ofHom (pick I y)
local notation "p" => ofHom (pt.from I)

private theorem last :
    ∃ adj : Bicategory.Adjunction p v, IsIso (v ◁ adj.unit) := by
  obtain ⟨η, h⟩ := ((TerminalCriteria.tfae I y).out 6 2).mp isFinal_stdSimplexOne_one
  obtain ⟨adj, e⟩ := TerminalCriteria.withUnit I y η h
  exact ⟨adj, by rw [e]; exact h⟩

private theorem first :
    ¬ ∀ z : point ⟶ I, IsRepresentableEquivalence (pt.from (mappingSpace K pt z (pick I x))) :=
  fun h ↦ not_isFinal_stdSimplexOne_zero (((TerminalCriteria.tfae I x).out 4 6).mp h)

private theorem incoming (z : point ⟶ I) :
    IsRepresentableEquivalence (pt.from (mappingSpace K pt z (pick I y))) := by
  have h := ((TerminalCriteria.tfae I y).out 6 4).mp isFinal_stdSimplexOne_one
  exact h z

end

end LeanFormalizations.InfinityCosmos.TerminalCriteriaTests
