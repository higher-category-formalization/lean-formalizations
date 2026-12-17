module

import LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalenceTests

open SSet

private abbrev point := (Δ[0] : SSet.{0})
private abbrev interval := coherentIso.{0}
private abbrev projection : interval ⟶ point := stdSimplex.isTerminalObj₀.from _
private abbrev collapse : (Δ[1] : SSet.{0}) ⟶ point := stdSimplex.isTerminalObj₀.from _
private abbrev inclusion : Over.mk (𝟙 point) ⟶ Over.mk projection :=
  Over.homMk coherentIso.sourceInclusion (stdSimplex.isTerminalObj₀.hom_ext _ _)

private instance : Subsingleton (point _⦋0⦌) :=
  ⟨fun x y ↦ stdSimplex.obj₀Equiv.injective (Fin.ext (by
    have hx := (stdSimplex.obj₀Equiv x).isLt
    have hy := (stdSimplex.obj₀Equiv y).isLt
    omega))⟩

private instance : Mono inclusion.left := by
  let : Mono (𝟙 (Δ[0] : SSet.{0})) := inferInstance
  exact mono_of_mono_fac (show inclusion.left ≫ projection = 𝟙 point from Over.w inclusion)

private theorem projection_rlp : (monomorphisms SSet.{0}).rlp projection := by
  let e := terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀.{0}
  have h : projection = terminal.from interval ≫ e.hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]
  exact (monomorphisms SSet.{0}).rlp.comp_mem _ _ coherentIso.rlp_terminal_from
    ((monomorphisms SSet.{0}).rlp.of_isIso _)

private theorem projection_left : leftFibrations projection := by
  rintro _ _ _ @⟨n, i, hi⟩
  exact projection_rlp (horn (n + 1) i).ι (monomorphisms.infer_property _)

private theorem projection_right : rightFibrations projection := by
  rintro _ _ _ @⟨n, i, hi⟩
  exact projection_rlp (horn (n + 1) i).ι (monomorphisms.infer_property _)

private theorem inclusion_vertex (v : point ⟶ point) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback v).map inclusion).left) :=
  kanIso_pullback_of_leftAnodyne_of_leftFibrations inclusion (leftFibrations.id_mem _)
    projection_left leftAnodyneExtensions_coherentSource v

-- The walking-isomorphism equivalence is not an isomorphism of simplicial sets.
example : ¬ IsIso inclusion.left := by
  intro h
  let : IsIso coherentIso.sourceInclusion.{0} := h
  have hs := (epi_iff_surjective (coherentIso.sourceInclusion.{0}.app (op ⦋0⦌))).1
    inferInstance
  obtain ⟨x, hx⟩ := hs coherentIso.x₁
  have hx₀ : x = stdSimplex.obj₀Equiv.symm 0 := Subsingleton.elim _ _
  rw [hx₀] at hx
  have hne : WalkingIso.zero.{0} ≠ WalkingIso.one := by decide
  rw [coherentIso.sourceInclusion_eq_const] at hx
  exact hne (congrArg (fun v : interval _⦋0⦌ ↦ v.obj 0) hx)

-- The test map identifies the two distinct endpoints of the walking arrow.
example : ¬ Mono collapse := by
  intro h
  have hinj := (mono_iff_injective (collapse.app (op ⦋0⦌))).1 inferInstance
  have he := hinj (Subsingleton.elim
    (collapse.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    (collapse.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
  exact (show (0 : Fin 2) ≠ 1 from by decide) (stdSimplex.obj₀Equiv.symm.injective he)

example : IsIso (toKanHomotopyCategory.map ((Over.pullback collapse).map inclusion).left) :=
  kanIso_pullback_of_leftFibrations_of_vertexFibers inclusion (leftFibrations.id_mem _)
    projection_left inclusion_vertex collapse

example : IsIso (toKanHomotopyCategory.map ((Over.pullback collapse).map inclusion).left) :=
  kanIso_pullback_of_rightFibrations_of_vertexFibers inclusion (rightFibrations.id_mem _)
    projection_right inclusion_vertex collapse

example : leftAnodyneExtensions inclusion.left :=
  leftAnodyne_of_mono_of_leftFibrations_of_vertexFibers inclusion
    (leftFibrations.id_mem _) projection_left inclusion_vertex

example : rightAnodyneExtensions inclusion.left :=
  rightAnodyne_of_mono_of_rightFibrations_of_vertexFibers inclusion
    (rightFibrations.id_mem _) projection_right inclusion_vertex

end LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalenceTests
