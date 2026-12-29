module

public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryEquivalence
public import Mathlib.CategoryTheory.Enriched.Opposite

/-!
# Adjunctions in the homotopy 2-category of the enriched opposite

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.4.1,
Digression 1.4.2, and the first step of the proof of Proposition 2.4.6.
The homotopy 2-category of the enriched opposite reverses 1-cells. The
local homotopy morphism of each 2-cell is preserved, and the two sides of
whiskering are exchanged. This carries a given adjunction to the adjunction
with reversed 1-cells and the original unit and counit viewed in the opposite.

The proof uses Mathlib's
[enriched opposite](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Opposite.lean#L42-L68)
by Daniel Carranza (copyright (c) 2024 Daniel Carranza), and follows the
[cartesian braiding comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L979-L988)
in the file by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz). The horizontal composition
proof uses the [Cat-enriched bicategory structure](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L249-L273)
by Mario Carneiro and Emily Riehl (copyright (c) 2025 Mario Carneiro).
The triangles use [bicategorical composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Tactic/CategoryTheory/BicategoricalComp.lean#L45-L52)
and [strict coherence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L55)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno).
All rights reserved. Mathlib and adapted portions are licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched MonoidalCategory SimplicialCategory Bicategory Opposite
open Functor.LaxMonoidal (μ)

universe u v

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

private theorem monoidal_map_braiding {V W : Type*} [Category* V] [Category* W]
    [CartesianMonoidalCategory V] [CartesianMonoidalCategory W]
    [BraidedCategory V] [BraidedCategory W] (F : V ⥤ W) [F.Monoidal] (P Q : V) :
    μ F P Q ≫ F.map (β_ P Q).hom = (β_ (F.obj P) (F.obj Q)).hom ≫ μ F Q P := by
  rw [← cancel_mono (Functor.Monoidal.μIso F Q P).inv]
  apply CartesianMonoidalCategory.hom_ext <;> simp [← F.map_comp]

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

/-- Reverse a 1-cell in the homotopy 2-category of the enriched opposite. -/
abbrev opOneCell (f : of X ⟶ of Y) : of (op Y) ⟶ of (op X) :=
  ofHom (show X ⟶ Y from f).op

/-- The local homs in the two homotopy 2-categories have the same underlying
homotopy morphisms, with each 1-cell replaced by its opposite. -/
def opTwoCell {f g : of X ⟶ of Y} : (f ⟶ g) ≃ (opOneCell f ⟶ opOneCell g) :=
  (twoCellEquiv (f := f) (g := g)).trans
    (twoCellEquiv (X := op Y) (Y := op X) (f := opOneCell f) (g := opOneCell g)).symm

/-- Passing to the enriched opposite preserves the underlying homotopy morphism. -/
theorem twoCellEquiv_opTwoCell {f g : of X ⟶ of Y} (η : f ⟶ g) :
    twoCellEquiv (X := op Y) (Y := op X) (opTwoCell η) = twoCellEquiv η := rfl

@[simp] theorem opTwoCell_id (f : of X ⟶ of Y) : opTwoCell (𝟙 f) = 𝟙 (opOneCell f) := rfl

@[simp] theorem opTwoCell_comp {f g h : of X ⟶ of Y} (η : f ⟶ g) (θ : g ⟶ h) :
    opTwoCell (η ≫ θ) = opTwoCell η ≫ opTwoCell θ := rfl

@[simp] theorem opTwoCell_eqToHom {f g : of X ⟶ of Y} (e : f = g) :
    opTwoCell (eqToHom e) = eqToHom (congrArg (fun k ↦ opOneCell k) e) := by
  cases e
  simp

private abbrev baseObj (W : C) : CatEnriched (TransportEnrichment SSet.hoFunctor.{v} C) := W

private abbrev opBaseObj (W : C) : CatEnriched (TransportEnrichment SSet.hoFunctor.{v} Cᵒᵖ) := op W

private theorem op_eComp :
    eComp Cat (opBaseObj.{u, v} Z) (opBaseObj.{u, v} Y) (opBaseObj.{u, v} X) =
      (β_ _ _).hom ≫ eComp Cat (baseObj.{u, v} X) (baseObj.{u, v} Y) (baseObj.{u, v} Z) := by
  change eComp Cat (C := TransportEnrichment SSet.hoFunctor.{v} Cᵒᵖ) (op Z) (op Y) (op X) =
    (β_ _ _).hom ≫ eComp Cat (C := TransportEnrichment SSet.hoFunctor.{v} C) X Y Z
  erw [TransportEnrichment.eComp_eq, TransportEnrichment.eComp_eq (C := C),
    eComp_op_eq, Functor.map_comp, ← Category.assoc, monoidal_map_braiding, Category.assoc]

open CatEnrichedOrdinary in
private theorem op_hComp {f f' : of X ⟶ of Y} {g g' : of Y ⟶ of Z}
    (η : f ⟶ f') (θ : g ⟶ g') :
    HEq (CatEnriched.hComp (Hom.base (opTwoCell θ)) (Hom.base (opTwoCell η)))
      (CatEnriched.hComp (Hom.base η) (Hom.base θ)) := by
  exact (congr_arg_heq (fun F ↦ F.toFunctor.map
    (X := (homEquiv g, homEquiv f)) (Y := (homEquiv g', homEquiv f')) (Hom.base θ, Hom.base η))
      (op_eComp (X := X) (Y := Y) (Z := Z))).trans (by rfl)

open CatEnrichedOrdinary in
/-- Horizontal composition exchanges the order of the two local 2-cells. -/
theorem opTwoCell_hComp {f f' : of X ⟶ of Y} {g g' : of Y ⟶ of Z}
    (η : f ⟶ f') (θ : g ⟶ g') :
    opTwoCell (hComp η θ) = hComp (opTwoCell θ) (opTwoCell η) := by
  apply Hom.ext
  change Hom.base (hComp η θ) = Hom.base (hComp (opTwoCell θ) (opTwoCell η))
  apply eq_of_heq
  simp only [hComp, base_mk]
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact (op_hComp η θ).symm

/-- Left whiskering becomes right whiskering in the enriched opposite. -/
theorem opTwoCell_whiskerLeft (f : of X ⟶ of Y) {g g' : of Y ⟶ of Z} (η : g ⟶ g') :
    opTwoCell (f ◁ η) = opTwoCell η ▷ opOneCell f := by
  change opTwoCell (CatEnrichedOrdinary.hComp (𝟙 f) η) =
    CatEnrichedOrdinary.hComp (opTwoCell η) (𝟙 (opOneCell f))
  rw [opTwoCell_hComp, opTwoCell_id]

/-- Right whiskering becomes left whiskering in the enriched opposite. -/
theorem opTwoCell_whiskerRight {f f' : of X ⟶ of Y} (η : f ⟶ f') (g : of Y ⟶ of Z) :
    opTwoCell (η ▷ g) = opOneCell g ◁ opTwoCell η := by
  change opTwoCell (CatEnrichedOrdinary.hComp η (𝟙 g)) =
    CatEnrichedOrdinary.hComp (𝟙 (opOneCell g)) (opTwoCell η)
  rw [opTwoCell_hComp, opTwoCell_id]

variable {f : of X ⟶ of Y} {g : of Y ⟶ of X}

/-- An adjunction in the native homotopy 2-category gives the reversed
adjunction in the homotopy 2-category of the enriched opposite. The ordinary
opposite identifies the endpoints of the unit and counit definitionally. -/
def opAdjunction (a : Bicategory.Adjunction f g) :
    Bicategory.Adjunction (opOneCell g) (opOneCell f) where
  unit := opTwoCell a.unit
  counit := opTwoCell a.counit
  left_triangle := by
    have h := congrArg opTwoCell a.right_triangle
    simpa [leftZigzag, rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc,
      BicategoricalCoherence.assoc', BicategoricalCoherence.refl,
      opTwoCell_whiskerLeft, opTwoCell_whiskerRight, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] using! h
  right_triangle := by
    have h := congrArg opTwoCell a.left_triangle
    simpa [leftZigzag, rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc,
      BicategoricalCoherence.assoc', BicategoricalCoherence.refl,
      opTwoCell_whiskerLeft, opTwoCell_whiskerRight, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] using! h

/-- The unit in the enriched opposite is the original unit on the reversed 1-cells. -/
theorem opAdjunction_unit (a : Bicategory.Adjunction f g) :
    (opAdjunction a).unit = opTwoCell a.unit := rfl

/-- The counit in the enriched opposite is the original counit on the reversed 1-cells. -/
theorem opAdjunction_counit (a : Bicategory.Adjunction f g) :
    (opAdjunction a).counit = opTwoCell a.counit := rfl

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
