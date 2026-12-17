module

import LeanFormalizations.Quasicategories.SimplicialSlicePullbackLifting
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.SimplicialSlicePullbackLiftingTests

open SSet

noncomputable section

private abbrev tetrahedron := (Δ[3] : SSet.{0})
private abbrev X := pullback (terminal.from coherentIso.{0}) (terminal.from tetrahedron)
private abbrev projection : X ⟶ tetrahedron := pullback.snd _ _

private theorem projection_right : rightFibrations projection := by
  apply rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
  rintro _ _ _ @⟨n, k, hk⟩
  exact coherentIso.rlp_terminal_from (horn (n + 1) k).ι inferInstance

-- This actual projection has a copy of the walking isomorphism in a vertex fiber.
example : ∃ s : coherentIso.{0} ⟶ X,
    s ≫ projection = SSet.const (stdSimplex.obj₀Equiv.symm 3) ∧
    s ≫ pullback.fst (terminal.from coherentIso.{0}) (terminal.from tetrahedron) = 𝟙 _ := by
  refine ⟨pullback.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 3))
    (terminalIsTerminal.hom_ext _ _), ?_, ?_⟩ <;> simp [projection]

private theorem projection_hornTests (n : ℕ) (k : Fin (n + 3)) (hk : 0 < k)
    (hn : k < Fin.last (n + 2)) (b : (Δ[n + 2] : SSet.{0}) ⟶ tetrahedron) :
    leftAnodyneExtensions ((Over.pullback projection).map
      (Over.homMk (horn (n + 2) k).ι :
        Over.mk ((horn (n + 2) k).ι ≫ b) ⟶ Over.mk b)).left := by
  have h : innerAnodyneExtensions (horn.{0} (n + 2) k).ι :=
    innerAnodyneExtensions.horn_ι hk hn
  exact leftAnodyne_pullback_of_rightFibrations projection_right _
    (fun _ _ q hq ↦ h q (leftFibrations_le_innerFibrations _ hq))

private abbrev coface : (Δ[2] : SSet.{0}) ⟶ tetrahedron := stdSimplex.δ (0 : Fin 4)
private abbrev innerHorn := (horn.{0} 2 (1 : Fin 3)).ι
private abbrev hornMap : Over.mk (innerHorn ≫ coface) ⟶ Over.mk coface :=
  Over.homMk innerHorn

-- The fixed-slice criterion applies over the nonidentity coface of the tetrahedron.
example : leftAnodyneExtensions ((Over.pullback projection).map hornMap).left :=
  (leftAnodyne_slicePullback_iff_innerHornPullbacks projection).2 projection_hornTests hornMap
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))

-- Both projections belong to the original induced pullback map.
example : ((Over.pullback projection).map hornMap).left ≫ pullback.fst coface projection =
      pullback.fst (innerHorn ≫ coface) projection ≫ innerHorn ∧
    ((Over.pullback projection).map hornMap).left ≫ pullback.snd coface projection =
      pullback.snd (innerHorn ≫ coface) projection := by
  simp [hornMap, Over.pullback_map_left]

end
end LeanFormalizations.Quasicategories.SimplicialSlicePullbackLiftingTests
