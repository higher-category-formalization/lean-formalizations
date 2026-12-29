module

import RiehlVerity.InfinityCosmos.InitialCriteria
import LeanFormalizations.Quasicategories.FilteredDiagrams

/-!
# The six tests on the non-discrete edge

Recover the specified counit at 0 and refute the outgoing mapping-space
test at 1 using the reversed edge.
-/

open CategoryTheory Limits SSet Bicategory MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.InfinityCosmos.InitialCriteriaTests

open HomotopyTwoCategory Quasicategories TerminalSlice

noncomputable section

private abbrev I : QCat.{0} :=
  ⟨Δ[1], (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory⟩

private abbrev x : I.obj _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev y : I.obj _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

local notation "K" => quasicategoryInfinityCosmos
local notation "v" => ofHom (pick I x)
local notation "p" => ofHom (pt.from I)

private theorem first :
    ∃ adj : Bicategory.Adjunction v p, IsIso (v ◁ adj.counit) := by
  have hx : Quasicategories.IsInitial I.obj x :=
    isFinal_stdSimplexOne_one.map_iso (stdSimplex.opIso ⦋1⦌).symm
  obtain ⟨ε, h⟩ := ((InitialCriteria.tfae I x).out 6 2).mp (isInitial_iff_boundary.mp hx)
  obtain ⟨adj, e, _⟩ := initialAdjunctionOfComponent K pt v ε
  exact ⟨adj, by rw [e]; exact h⟩

private theorem last :
    ¬ ∀ z : point ⟶ I, IsRepresentableEquivalence (pt.from (mappingSpace K pt (pick I y) z)) := by
  intro h
  have hy := (InitialCriteria.initial_iff I y).mp (((InitialCriteria.tfae I y).out 4 1).mp h)
  exact not_isFinal_stdSimplexOne_zero (IsFinal.map_iso hy (stdSimplex.opIso ⦋1⦌))

private theorem outgoing (z : point ⟶ I) :
    IsRepresentableEquivalence (pt.from (mappingSpace K pt (pick I x) z)) := by
  have h := ((InitialCriteria.tfae I x).out 1 4).mp (Nonempty.intro first.choose)
  exact h z

end

end LeanFormalizations.InfinityCosmos.InitialCriteriaTests
