module

import LeanFormalizations.InfinityCosmos.VaryingAdjunctionTriangles
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Varying unit, counit and triangle representatives under the coherent nerve

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open CartesianMonoidalCategory (fst snd tensorHom_fst tensorHom_snd)
open scoped Simplicial

namespace LeanFormalizations.VaryingAdjunctionTrianglesTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open Varying HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V


variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

private theorem loc (U V : QCat.{0}) : categoricalEquivalences (E.map U V) :=
  coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence U V

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "k" => jointAdjunctionRepresentativesMap f g E (loc X X) (loc X Y) (loc Y X) (loc Y Y)
local notation "m" => Varying.compare f g E (loc X X) (loc X Y) (loc Y X) (loc Y Y)

theorem comparison :
    Fibration (projection f g) ∧ Fibration (projection Ff Fg) ∧
    HasSimplicialHomotopyInverse k ∧ HasSimplicialHomotopyInverse m ∧
    m ≫ projection Ff Fg = projection f g ≫ k :=
  ⟨fibration_projection _ _, fibration_projection _ _,
    hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap f g E
      (loc X X) (loc X Y) (loc Y X) (loc Y Y),
    compare_inverse f g E (loc X X) (loc X Y) (loc Y X) (loc Y Y),
    compare_projection f g E (loc X X) (loc X Y) (loc Y X) (loc Y Y)⟩

theorem both_triangles {T : SSet.{0}} (a : T ⟶ choices f g) :
    (a ≫ m) ≫ diagrams Ff Fg ≫ fst _ _ =
      a ≫ diagrams f g ≫ fst _ _ ≫ extensionCorePostcomp Δ[2] (E.map X Y) ∧
    (a ≫ m) ≫ diagrams Ff Fg ≫ snd _ _ =
      a ≫ diagrams f g ≫ snd _ _ ≫ extensionCorePostcomp Δ[2] (E.map Y X) := by
  have h := compare_diagrams f g E (loc X X) (loc X Y) (loc Y X) (loc Y Y)
  constructor <;> rw [← Category.assoc, Category.assoc a, h, Category.assoc, Category.assoc, post]
  · rw [tensorHom_fst]
  · rw [tensorHom_snd]

theorem each_point (z : Δ[0] ⟶ (jointAdjunctionRepresentatives f g : SSet)) :
    ∃ x : Δ[0] ⟶ choices f g, x ≫ projection f g = z ∧
      (x ≫ m) ≫ projection Ff Fg = z ≫ k := by
  obtain ⟨x, hx⟩ := lift_point f g z
  exact ⟨x, hx, by rw [Category.assoc, (comparison f g).2.2.2.2, ← Category.assoc, hx]⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ x : Δ[0] ⟶ choices i i,
      jointAdjunctionComponentsEquiv i i (π₀.mk (SSet.yonedaEquiv (x ≫ projection i i))) =
        Bicategory.Adjunction.id (of A) := by
  let e := jointAdjunctionComponentsEquiv i i
  obtain ⟨z, hz⟩ := π₀.mk_surjective (e.symm (Bicategory.Adjunction.id (of A)))
  obtain ⟨x, hx, _⟩ := each_point i i (SSet.yonedaEquiv.symm z)
  refine ⟨x, ?_⟩
  rw [hx, Equiv.apply_symm_apply, hz]
  exact e.apply_symm_apply _

end

end LeanFormalizations.VaryingAdjunctionTrianglesTests
