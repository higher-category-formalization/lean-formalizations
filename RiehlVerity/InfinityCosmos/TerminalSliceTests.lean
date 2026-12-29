module

import RiehlVerity.InfinityCosmos.TerminalSlice
import LeanFormalizations.Quasicategories.FilteredDiagrams

/-!
# Terminality on the standard edge

The unique map to the point has the last vertex as a right adjoint.
The first vertex cannot be such a right adjoint.
-/

open CategoryTheory Limits SSet MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.InfinityCosmos.TerminalSliceTests

open HomotopyTwoCategory Quasicategories TerminalSlice

noncomputable section

private abbrev I : QCat.{0} :=
  ⟨Δ[1], (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory⟩

private abbrev x : I.obj _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev y : I.obj _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

private theorem last :
    Nonempty (Bicategory.Adjunction (ofHom (pt.from I)) (ofHom (pick I y))) ∧
    (monomorphisms SSet.{0}).rlp (leftJoinExtensionsProjection (SSet.const y : Δ[0] ⟶ I.obj)) := by
  have h := (terminal_iff_final I y).mpr isFinal_stdSimplexOne_one
  exact ⟨h, (terminal_iff I y).mp h⟩

private theorem first :
    ¬ Nonempty (Bicategory.Adjunction (ofHom (pt.from I)) (ofHom (pick I x))) :=
  fun h ↦ not_isFinal_stdSimplexOne_zero ((terminal_iff_final I x).mp h)

end

end LeanFormalizations.InfinityCosmos.TerminalSliceTests
