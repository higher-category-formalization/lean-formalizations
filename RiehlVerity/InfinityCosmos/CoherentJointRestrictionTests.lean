module

import RiehlVerity.InfinityCosmos.CoherentJointRestriction
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

/-!
# Simultaneous restriction along the two native comparisons
-/

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial

universe v

namespace LeanFormalizations.CoherentJointRestrictionTests

open InfinityCosmos HomotopyTwoCategory WalkingAdjunction CoherentRestriction
open CompleteSegalSpaces AdjunctionTriangles

noncomputable section


section Identity

open MonoidalCategory Quasicategories Quasicategories.FixedFunctionMappingSpace EnrichedCategory Opposite

variable {C : Type*} [Category.{v} C] [SimplicialCategory C] (X : C) (T : SSet.{v})

private abbrev both : Adj.{v} → C := fun _ ↦ X
local notation "target" => CoherentTriangles.onLabels (both X)

/-- Collapse all four homs to the corresponding enriched identity. -/
private def trivialFamily :
    Family (C := Adj.{v}) (D := target) (fun z ↦ z) T where
  hom _ _ :=
    { app d _ := TypeCat.ofHom fun _ ↦ (eId SSet X).app d PUnit.unit
      naturality := fun {m n} j _ ↦ by
        apply ConcreteCategory.hom_ext
        intro t
        exact NatTrans.naturality_apply (eId SSet X) j PUnit.unit }
  unit _ _ _ := rfl
  comp _ _ _ d _ _ _ :=
    (congrArg (fun m ↦ m.app d ((eId SSet X).app d PUnit.unit))
      (e_id_comp SSet.{v} X X)).symm

example : Nonempty (T ⟶ fixedArrows (both X) (𝟙 (of X)) (𝟙 (of X))) := by
  let a := (familyEquiv (C := Adj.{v}) (D := target) (fun z ↦ z) T).symm (trivialFamily X T)
  refine ⟨(homFiberAtVertexEquiv (arrowPair (both X)) _).symm ⟨a, ?_⟩⟩
  have h : homEquiv' X X (𝟙 (of X)) = (eId SSet X).app (op ⦋0⦌) PUnit.unit := by
    change (eHomEquiv SSet (𝟙 X)).app _ PUnit.unit = _
    rw [eHomEquiv_id]
  change _ = SSet.const (Y := sHom X X ⊗ sHom X X)
    (homEquiv' X X (𝟙 (of X)), homEquiv' X X (𝟙 (of X)))
  rw [h]
  ext d t
  all_goals
    exact NatTrans.naturality_apply (eId SSet X) (d.unop.const ⦋0⦌ 0).op PUnit.unit

end Identity

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance css (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance qcat (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

section

variable (φ : Adj.{v} → CompleteSegalSpace.{v})
    (f : of (φ high) ⟶ of (φ low)) (g : of (φ low) ⟶ of (φ high))

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence

theorem rowZero_square :
    push φ f g E ≫ restriction (fun i ↦ (E).obj (φ i)) (imageArrow E f) (imageArrow E g) =
      restriction φ f g ≫ jointAdjunctionRepresentativesMap f g E
        (e _ _) (e _ _) (e _ _) (e _ _) :=
  restriction_post φ f g E (e _ _) (e _ _) (e _ _) (e _ _)

end

section

variable (φ : Adj.{v} → QCat.{v})
    (f : of (φ high) ⟶ of (φ low)) (g : of (φ low) ⟶ of (φ high))

local notation "E" => coherentNerveNativeEnrichedFunctor
local notation "e" => coherentNerveNative_hom_categoricalEquivalence

theorem coherentNerve_square :
    push φ f g E ≫ restriction (fun i ↦ (E).obj (φ i)) (imageArrow E f) (imageArrow E g) =
      restriction φ f g ≫ jointAdjunctionRepresentativesMap f g E
        (e _ _) (e _ _) (e _ _) (e _ _) :=
  restriction_post φ f g E (e _ _) (e _ _) (e _ _) (e _ _)

end

end

end LeanFormalizations.CoherentJointRestrictionTests
