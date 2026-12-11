module

public import LeanFormalizations.InfinityCosmos.Basic
public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalConicalProducts
public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalConicalTowers
public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensorMaps
public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalRepresentables
public import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps

import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The complete Segal ∞-cosmos

The native zero-row enrichment and actual Reedy fibrations satisfy
Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.1.
This uses the conical limits and the universal simplicial cotensor
maps of the existing complete Segal space category.
-/

@[expose] public section

open CategoryTheory Enriched Limits MorphismProperty Opposite SimplicialCategory
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- Complete Segal spaces form an ∞-cosmos in the native zero-row
enrichment with the Reedy fibrations as isofibrations. -/
noncomputable def completeSegalSpaceInfinityCosmos : InfinityCosmos CompleteSegalSpace.{u} where
  isofibrations X Y f := IsReedyFibration f.hom
  functorSpaceQuasicategory := quasicategory_completeSegalSpace_eHom
  terminal := inferInstance
  products _ := inferInstance
  pullback := hasConicalPullbackOfReedyFibration
  tower := hasConicalLimitReedyTower
  cotensor := completeSegalSpaceSimplicialCotensor
  isofibration_of_isIso {X Y} f hf := by
    let : IsIso f := hf
    let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
    exact isReedyFibration_of_isIso (I.map f)
  isofibration_to_terminal {X T} hT f := by
    let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
    exact (isReedyFibration_iff_isReedyFibrant_of_isTerminal (hT.isTerminalObj I T) (I.map f)).2
      X.property.1.1
  isofibration_comp := isReedyFibration_comp
  isofibration_piMap := completeSegalSpace_isReedyFibration_piMap
  isofibration_of_isPullback {_ X Y Z a b f g} h hf := by
    let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
    let : CreatesLimit (cospan f g) I := createsPullbackOfReedyFibration f g hf
    let : HasLimit (cospan f g ⋙ I) := hasLimit_of_iso (cospanCompIso I f g).symm
    exact isReedyFibration_of_isPullback (I.map_isPullback h) hf
  isofibration_towerProjection := isReedyFibration_limitπ_zero_of_reedyTower
  leibnizPullback := by
    intro K L i hi X Y f hf
    exact completeSegalSpaceSimplicialCotensor_hasConicalLeibnizPullback i hf
  isofibration_leibnizMap := by
    intro K L i hi X Y f hf
    exact completeSegalSpaceSimplicialCotensor_leibniz_isReedyFibration i hf
  representable_isofibration := quasicategoryIsofibrations_map_completeSegalSpace_eCoyoneda

/-- The chosen isofibration class is the actual Reedy class. -/
theorem completeSegalSpaceInfinityCosmos_isofibrations_iff
    {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y) :
    completeSegalSpaceInfinityCosmos.isofibrations f ↔ IsReedyFibration f.hom :=
  Iff.rfl

-- The model pulls back the terminal projection of a discrete complete
-- Segal space to the directed three-point nerve. Verify the model's
-- representable and Leibniz conditions for that actual map.
set_option backward.isDefEq.respectTransparency false in
example :
    let M := completeSegalSpaceInfinityCosmos.{0}
    let Y := coherentNerveOnQCat.obj (⟨nerve (Fin 3), inferInstance⟩ : SSet.QCat.{0})
    let D : CompleteSegalSpace.{0} := ⟨constantDiscrete Bool, isCompleteSegalSpaceSpec_constantDiscrete Bool⟩
    let p := terminal.from D
    let g := terminal.from Y
    let hp := M.isofibration_to_terminal terminalIsTerminal p
    letI : HasPullback p g := (M.pullback p g hp).toHasLimit
    let f := pullback.snd p g
    let hf := M.isofibration_of_isPullback (IsPullback.of_hasPullback p g) hp
    let K := (SSet.boundary.{0} 1).toSSet
    let L := (Δ[1] : SSet.{0})
    let i := (SSet.boundary.{0} 1).ι
    letI : HasPullback ((M.cotensor K (pullback p g)).postcompose (M.cotensor K Y) f)
        ((M.cotensor L Y).restrict (M.cotensor K Y) i) := (M.leibnizPullback i f hf).toHasLimit
    SSet.quasicategoryIsofibrations ((eCoyoneda SSet.{0} Y).map f) ∧
      IsReedyFibration
        ((M.cotensor L (pullback p g)).leibnizMap (M.cotensor K (pullback p g))
          (M.cotensor L Y) (M.cotensor K Y) i f).hom := by
  intro M Y D p g hp f hf K L i
  let : Mono i := inferInstanceAs (Mono ((SSet.boundary.{0} 1).ι))
  exact ⟨M.representable_isofibration Y hf, M.isofibration_leibnizMap i f hf⟩

end LeanFormalizations.CompleteSegalSpaces
