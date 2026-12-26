module

import LeanFormalizations.InfinityCosmos.UnitChoiceImages
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Native images of varying triples in both directions

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.UnitChoiceImagesTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open UnitChoices HomotopicalAlgebra MorphismProperty Limits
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

local notation "N" => UnitChoices.image E f g (loc X X) (loc X Y) (loc Y X) (loc Y Y)

theorem coherentNerve :
    HasSimplicialHomotopyInverse N ∧
      N ≫ unit (imageArrow E f) (imageArrow E g) =
        unit f g ≫ eligibleUnitRepresentativesMap E f g (loc X X) (loc X Y) (loc Y X) (loc Y Y) ∧
      N ≫ counit (imageArrow E f) (imageArrow E g) = counit f g ≫ counitMappingFiberMap E f g :=
  ⟨image_inverse _ _ _ _ _ _ _, image_unit _ _ _ _ _ _ _, image_counit _ _ _ _ _ _ _⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ a : Δ[0] ⟶ obj i i,
      MonoidalClosed.uncurry
        (a ≫ UnitChoices.image E i i (loc A A) (loc A A) (loc A A) (loc A A) ≫
          triangle (imageArrow E i) (imageArrow E i)) =
        MonoidalClosed.uncurry (a ≫ triangle i i) ≫ E.map A A := by
  obtain ⟨r, s, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨adj, hu, _⟩ := (exists_adjunction_iff i i _ _).mpr ⟨s, r⟩
  let z : (eligibleUnitRepresentatives i i : SSet) _⦋0⦌ :=
    ⟨_, (mem_eligibleUnitRepresentatives_iff i i _).mpr ⟨adj, hu⟩⟩
  obtain ⟨k, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms (trivial_unit i i)
  refine ⟨SSet.yonedaEquiv.symm z ≫ k, ?_⟩
  rw [image_triangle, ← Category.assoc, MonoidalClosed.uncurry_natural_right]

section
variable {P Q : CompleteSegalSpace.{0}} (a : of P ⟶ of Q) (b : of Q ⟶ of P)
local notation "F" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "M" => UnitChoices.image F a b (e P P) (e P Q) (e Q P) (e Q Q)

theorem relative {K L : SSet.{0}} (j : K ⟶ L) [Mono j]
    (x : K ⟶ obj a b) (y : L ⟶ obj (imageArrow F a) (imageArrow F b)) (h : x ≫ M = j ≫ y) :
    ∃ w : L ⟶ obj a b, j ≫ w = x ∧ w ≫ M = y ∧
      MonoidalClosed.uncurry (w ≫ triangle a b) ≫ (F).map Q P =
        MonoidalClosed.uncurry (y ≫ triangle (imageArrow F a) (imageArrow F b)) := by
  have := rowZero_unitChoice_lifts a b j (monomorphisms.infer_property j)
  have sq : CommSq x j M y := ⟨h⟩
  obtain ⟨w, h₁, h₂⟩ : ∃ w, j ≫ w = x ∧ w ≫ M = y := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨w, h₁, h₂, ?_⟩
  rw [← h₂, Category.assoc, image_triangle,
    ← Category.assoc, MonoidalClosed.uncurry_natural_right]

end

end

end LeanFormalizations.UnitChoiceImagesTests
