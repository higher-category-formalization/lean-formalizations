module

import LeanFormalizations.Quasicategories.OneSidedReplacementPairing
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.LeftFibrationSmooth

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.OneSidedReplacementPairingTests

open SSet

noncomputable section

private abbrev point := (Δ[0] : SSet.{0})
private abbrev triangle := (Δ[2] : SSet.{0})
private abbrev collapse : triangle ⟶ point := stdSimplex.isTerminalObj₀.from _
private abbrev middle : point ⟶ triangle := SSet.const (stdSimplex.obj₀Equiv.symm 1)
private abbrev isoProjection : coherentIso.{0} ⟶ point := stdSimplex.isTerminalObj₀.from _

private theorem isoProjection_left : leftFibrations isoProjection := by
  let e := terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀.{0}
  have h : isoProjection = terminal.from coherentIso.{0} ≫ e.hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rintro _ _ _ @⟨n, i, hi⟩
  let W := (monomorphisms SSet.{0}).rlp
  have hl : W isoProjection := by
    rw [h]
    exact W.comp_mem _ _ coherentIso.rlp_terminal_from (W.of_isIso _)
  exact hl (horn (n + 1) i).ι (monomorphisms.infer_property _)

private def leftReplacement :
    MapFactorizationData leftAnodyneExtensions leftFibrations (middle ≫ collapse) where
  Z := coherentIso.{0}
  i := coherentIso.sourceInclusion
  p := isoProjection
  fac := stdSimplex.isTerminalObj₀.hom_ext _ _
  hi := leftAnodyneExtensions_coherentSource
  hp := isoProjection_left

private def rightReplacement :
    MapFactorizationData rightAnodyneExtensions rightFibrations (middle ≫ collapse) where
  Z := point
  i := 𝟙 _
  p := 𝟙 _
  fac := stdSimplex.isTerminalObj₀.hom_ext _ _
  hi := rightFibrations.llp.of_isIso _
  hp := rightFibrations.id_mem _

-- The two middle vertices have an actual common point before replacing either source.
example : Nonempty ((pullback middle middle) _⦋0⦌) :=
  ⟨(pullback.lift (𝟙 point) (𝟙 point) rfl).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)⟩

-- The change of base identifies distinct vertices of the standard two-simplex.
example : ¬ Mono collapse := by
  intro h
  let x : triangle _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let y : triangle _⦋0⦌ := stdSimplex.obj₀Equiv.symm 2
  have hh : collapse.app (op ⦋0⦌) x = collapse.app (op ⦋0⦌) y := by
    apply stdSimplex.obj₀Equiv.injective
    apply Fin.ext
    have hx := (stdSimplex.obj₀Equiv (collapse.app (op ⦋0⦌) x)).isLt
    have hy := (stdSimplex.obj₀Equiv (collapse.app (op ⦋0⦌) y)).isLt
    omega
  have he := (mono_iff_injective (collapse.app (op ⦋0⦌))).1 inferInstance hh
  exact (show (0 : Fin 3) ≠ 2 from by decide) (stdSimplex.obj₀Equiv.symm.injective he)

private abbrev covariantUnit := factoredBaseChangeUnit collapse middle leftReplacement
private abbrev contravariantUnit := factoredBaseChangeUnit collapse middle rightReplacement
private abbrev covariantComparison := ((Over.pullback middle).map covariantUnit).left
private abbrev contravariantComparison := ((Over.pullback middle).map contravariantUnit).left

-- Composing the actual units into the common pairing retains the chosen walking-isomorphism vertex.
example : ∃ (l : _ ⟶ pullback leftReplacement.p rightReplacement.p)
    (r : _ ⟶ pullback leftReplacement.p rightReplacement.p),
    covariantComparison ≫ l = (pullbackSymmetry middle middle).hom ≫ contravariantComparison ≫ r ∧
    (covariantComparison ≫ l) ≫ pullback.fst leftReplacement.p rightReplacement.p =
      pullback.fst middle middle ≫ coherentIso.sourceInclusion ∧
    (covariantComparison ≫ l) ≫ pullback.snd leftReplacement.p rightReplacement.p =
      pullback.snd middle middle := by
  obtain ⟨l, r, _, _, h₁, h₂, _, _, h⟩ :=
    exists_factoredBaseChangeUnit_pairing collapse middle middle leftReplacement rightReplacement
  refine ⟨l, r, h, ?_, ?_⟩
  · rw [Category.assoc, h₁]
    simpa [covariantComparison, covariantUnit, Over.pullback_map_left] using
      (show pullback.fst middle middle ≫ leftReplacement.i =
        pullback.fst middle middle ≫ coherentIso.sourceInclusion from rfl)
  · rw [Category.assoc, h₂]
    simp [covariantComparison, covariantUnit, Over.pullback_map_left, rightReplacement]

example : IsIso (toKanHomotopyCategory.map covariantComparison) ↔
    IsIso (toKanHomotopyCategory.map contravariantComparison) :=
  kanIso_pullback_factoredBaseChangeUnit_iff collapse middle middle leftReplacement rightReplacement

private abbrev sourceInclusionOverPoint : Over.mk (𝟙 point) ⟶ Over.mk isoProjection :=
  Over.homMk coherentIso.sourceInclusion (stdSimplex.isTerminalObj₀.hom_ext _ _)

-- Testing the point inclusion in the walking isomorphism against right fibrations
-- suffices for the particular nonmonic triangle test.
example : IsIso (toKanHomotopyCategory.map
    ((Over.pullback collapse).map sourceInclusionOverPoint).left) := by
  apply kanIso_pullback_of_leftFibrations_of_rightFibrationTests sourceInclusionOverPoint
    (leftFibrations.id_mem _) isoProjection_left _ collapse
  intro T t ht
  exact isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _
      (leftAnodyne_pullback_of_rightFibrations ht sourceInclusionOverPoint
        leftAnodyneExtensions_coherentSource))

end
end LeanFormalizations.Quasicategories.OneSidedReplacementPairingTests
