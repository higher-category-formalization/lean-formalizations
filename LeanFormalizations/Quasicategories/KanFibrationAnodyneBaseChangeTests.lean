module

import LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChange
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory Limits HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChangeTests
open SSet

private abbrev I := (Δ[1] : SSet.{0})
private abbrev K := (SimplicialObject.const (Type 0)).obj (Fin 2)
private abbrev T := (SimplicialObject.const (Type 0)).obj Unit
private abbrev q : K ⟶ T := SSet.const ()
private abbrev c : I ⟶ T := SSet.const ()
private noncomputable abbrev projection : pullback q c ⟶ I := pullback.snd q c

private theorem projection_kan : Fibration projection := by
  let : Fibration q := SSet.fibration_of_const q
  exact kanFibration_pullback_snd q c

private def edgeHorn (i : Fin 2) :
    Over.mk ((SSet.horn.{0} 1 i).ι ≫ 𝟙 I) ⟶ Over.mk (𝟙 I) := Over.homMk _

-- Both opposite horn tests over the actual nondegenerate walking edge.
private theorem bothEndpointHorns :
    anodyneExtensions ((Over.pullback projection).map (edgeHorn 0)).left ∧
    anodyneExtensions ((Over.pullback projection).map (edgeHorn 1)).left := by
  let := projection_kan
  exact ⟨anodyneExtensions_horn_slicePullback_of_kanFibration projection 0 0 (𝟙 I),
    anodyneExtensions_horn_slicePullback_of_kanFibration projection 0 1 (𝟙 I)⟩

private theorem endpointHorns_inverted (i : Fin 2) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback projection).map (edgeHorn i)).left) := by
  let := projection_kan
  exact isIso_toKanHomotopyCategory_map_slicePullback_of_anodyne_of_kanFibration projection
    (edgeHorn i) (SSet.anodyneExtensions.horn_ι i)

#print axioms anodyneExtensions_horn_slicePullback_of_kanFibration
#print axioms anodyneExtensions_slicePullback_of_kanFibration
#print axioms isIso_toKanHomotopyCategory_map_slicePullback_of_anodyne_of_kanFibration
#print axioms bothEndpointHorns
#print axioms endpointHorns_inverted

end LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChangeTests
