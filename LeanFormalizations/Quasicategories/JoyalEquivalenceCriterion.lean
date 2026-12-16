module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CoherentMappingSpaceTransport
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.IsofibrationEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.MappingSpaceTransport

/-!
# Joyal's criterion for categorical equivalences

[Cisinski, Theorem 3.9.7](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=149) and
[Kerodon, Theorem 4.8.4.1](https://kerodon.net/tag/01JX). The fully faithful
test uses the induced maps on right mapping spaces, which are Kan complexes.

For the converse, factor the map as a categorical equivalence followed by
an isofibration. Cancel the first factor on each right mapping space in the
Kan homotopy category. Essential surjectivity and transport along isomorphisms
of the two endpoints extend the test to all pairs in the intermediate
quasicategory, where the isofibration criterion applies.
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open scoped Simplicial

set_option autoImplicit false

universe u

namespace LeanFormalizations.Quasicategories

private theorem joyalConditions_of_categoricalEquivalence
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    (mapHomotopyCategory f).EssSurj ∧
      ∀ x y, HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) := by
  let : (mapHomotopyCategory f).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  exact (hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_cylinderMappingFiberMap f x y).2
    (hasSimplicialHomotopyInverse_cylinderMappingFiberMap f hf x y)

/-- Joyal's criterion for a categorical equivalence between quasicategories, using essential
surjectivity on homotopy categories and the actual right mapping-space maps. -/
theorem categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    categoricalEquivalences f ↔ (mapHomotopyCategory f).EssSurj ∧
      ∀ x y, HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) := by
  refine ⟨joyalConditions_of_categoricalEquivalence f, ?_⟩
  rintro ⟨hEss, hFull⟩
  let d := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations f
  have hi : categoricalEquivalences d.i :=
    (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ d.hi).2
  let : InnerFibration d.p := ((quasicategoryIsofibrations_iff d.p).1 d.hp).1
  let : d.Z.Quasicategory := quasicategory_of_innerFibration d.p
  obtain ⟨leftEssSurj, leftMappingSpaces⟩ := joyalConditions_of_categoricalEquivalence d.i hi
  have hComp : mapHomotopyCategory d.i ⋙ mapHomotopyCategory d.p = mapHomotopyCategory f := by
    change ((hoFunctor.map d.i) ≫ (hoFunctor.map d.p)).toFunctor = (hoFunctor.map f).toFunctor
    rw [← Functor.map_comp, d.fac]
  let : (mapHomotopyCategory f).EssSurj := hEss
  have rightEssSurj : (mapHomotopyCategory d.p).EssSurj := ⟨fun y ↦ by
    obtain ⟨x, hx⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f) y
    refine ⟨(mapHomotopyCategory d.i).obj x, ?_⟩
    change Nonempty ((mapHomotopyCategory d.i ⋙ mapHomotopyCategory d.p).obj x ≅ y)
    rwa [hComp]⟩
  -- Cancel the left factor in the Kan homotopy category on each image pair.
  have onImage (x y : X _⦋0⦌) :
      HasSimplicialHomotopyInverse
        (rightMappingSpaceMap d.p (d.i.app (op ⦋0⦌) x) (d.i.app (op ⦋0⦌) y)) := by
    let x' := d.i.app (op ⦋0⦌) x
    let y' := d.i.app (op ⦋0⦌) y
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace x' y').KanComplex := rightMappingSpace_kanComplex x' y'
    let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let K := toKanHomotopyCategory.{u}
    let : IsIso (K.map (rightMappingSpaceMap d.i x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (leftMappingSpaces x y)
    have h := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (hFull x y)
    change IsIso (K.map (rightMappingSpaceMap f x y)) at h
    rw [← d.fac, rightMappingSpaceMap_comp, K.map_comp] at h
    let : (rightMappingSpace (d.p.app (op ⦋0⦌) x') (d.p.app (op ⦋0⦌) y')).KanComplex :=
      rightMappingSpace_kanComplex _ _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((isIso_comp_left_iff (K.map (rightMappingSpaceMap d.i x y)) _).1 h)
  -- Every ordered pair in the intermediate quasicategory is isomorphic to an image pair.
  let : (mapHomotopyCategory d.i).EssSurj := leftEssSurj
  have rightMappingSpaces (x y : d.Z _⦋0⦌) :
      HasSimplicialHomotopyInverse (rightMappingSpaceMap d.p x y) := by
    obtain ⟨a, ⟨ex⟩⟩ :=
      Functor.EssSurj.mem_essImage (F := mapHomotopyCategory d.i) (HomotopyCategory.mk x)
    obtain ⟨b, ⟨ey⟩⟩ :=
      Functor.EssSurj.mem_essImage (F := mapHomotopyCategory d.i) (HomotopyCategory.mk y)
    obtain ⟨x₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
    obtain ⟨y₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
    exact (hasSimplicialHomotopyInverse_rightMappingSpaceMap_iff_of_isomorphic_vertices
      d.p ex ey).1 (onImage x₀ y₀)
  have hp := categoricalEquivalence_of_isofibration_of_fullyFaithful_of_essSurj
    d.p d.hp rightEssSurj rightMappingSpaces
  rw [← d.fac]
  exact categoricalEquivalences.comp_mem _ _ hi hp

end LeanFormalizations.Quasicategories
