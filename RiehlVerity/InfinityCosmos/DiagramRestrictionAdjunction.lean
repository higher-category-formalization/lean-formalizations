module

public import RiehlVerity.InfinityCosmos.CotensorWeightAction
public import RiehlVerity.InfinityCosmos.HomotopyOppositeAdjunction
public import RiehlVerity.InfinityCosmos.CosmologicalAdjunctionCreation

/-!
# Adjunctions of diagram restriction

Riehl–Verity, *Elements of ∞-Category Theory*, proof of Proposition 2.4.6.
An adjunction of simplicial weights induces an adjunction between the actual
restriction maps in an arbitrary ∞-cosmos. The diagonal equations follow by
factoring a constant diagram through the chosen cotensor at the monoidal unit.
In the homotopy 2-category of weights, all 2-cells into the point are unique.

The adjunction uses Mathlib's
[transport along a strict pseudofunctor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L374-L401)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
The diagonal proof uses the [subsingleton homotopy category law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L465-L471)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and
Emily Riehl), and the [strict bicategory whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L60-L80)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory CartesianMonoidalCategory
open MonoidalClosed SimplicialCategory Opposite
open scoped Simplicial MonoidalCategory

universe u v

namespace LeanFormalizations.InfinityCosmos.DiagramLimits

open HomotopyTwoCategory SimplicialCotensor

noncomputable section

private theorem toUnit_twoCell_subsingleton {I : SSet.{v}}
    {f g : of I ⟶ of (𝟙_ SSet.{v})} (α β : f ⟶ g) : α = β := by
  let P := sHom I (𝟙_ SSet.{v})
  have h : Limits.IsTerminal P :=
    Limits.IsTerminal.ofUniqueHom (fun X ↦ curry (toUnit (I ⊗ X)))
      (fun X p ↦ uncurry_injective (isTerminalTensorUnit.hom_ext _ _))
  have hdeg (n : ℕ) : Subsingleton (P.obj (op ⦋n⦌)) :=
    ⟨fun _ _ ↦ SSet.yonedaEquiv.symm.injective (h.hom_ext _ _)⟩
  let T := (SSet.truncation 2).obj P
  let zero : SimplexCategory.Truncated 2 := ⟨⦋0⦌, by decide⟩
  let one : SimplexCategory.Truncated 2 := ⟨⦋1⦌, by decide⟩
  let : Unique (T.obj (op zero)) :=
    ⟨⟨SSet.yonedaEquiv (h.from _)⟩, fun _ ↦ (hdeg 0).elim _ _⟩
  let : Subsingleton (T.obj (op one)) := hdeg 1
  let := SSet.Truncated.HomotopyCategory.subsingleton_hom T
    (SSet.HomotopyCategory.mk (homEquiv' I (𝟙_ SSet) f))
    (SSet.HomotopyCategory.mk (homEquiv' I (𝟙_ SSet) g))
  exact twoCellEquiv.injective (Subsingleton.elim _ _)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (A : C) {I J L : SSet.{v}}

private abbrev weight (K : InfinityCosmos C) (A : C) := weightAction (fun J ↦ K.cotensor J A)

/-- The image of a shape 2-cell, with its endpoints identified with the actual
restriction maps. -/
def restrictTwoCell {f g : I ⟶ J} (α : ofHom f ⟶ ofHom g) :
    restriction K A f ⟶ restriction K A g :=
  eqToHom (weightAction_map_diagramRestriction K f).symm ≫
    (weightAction (fun J ↦ K.cotensor J A)).map₂ (opTwoCell α) ≫ eqToHom (weightAction_map_diagramRestriction K g)

set_option backward.isDefEq.respectTransparency false in
private theorem mapTwoCell_whisker_toUnit {f g : I ⟶ J} (α : ofHom f ⟶ ofHom g) :
    ∃ e, (weight K A).map (ofHom (toUnit J).op) ◁ (weight K A).map₂ (opTwoCell α) =
      eqToHom e := by
  let p := ofHom (toUnit J).op
  let F := weight K A
  have e : ofHom f ≫ ofHom (toUnit J) = ofHom g ≫ ofHom (toUnit J) :=
    (isTerminalTensorUnit (C := SSet.{v})).hom_ext (f ≫ toUnit J) (g ≫ toUnit J)
  have hα : α ▷ ofHom (toUnit J) = eqToHom e := toUnit_twoCell_subsingleton _ _
  have h : p ◁ opTwoCell α = eqToHom (congrArg opOneCell e) :=
    (opTwoCell_whiskerRight α (ofHom (toUnit J))).symm.trans
      ((congrArg opTwoCell hα).trans (opTwoCell_eqToHom e))
  have hmap := F.toPseudofunctor.map₂_whisker_left p (opTwoCell α)
  erw [h, PrelaxFunctor.map₂_eqToHom, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso] at hmap
  simp only [eqToIso.hom, eqToIso.inv] at hmap
  let ef := F.map_comp p (opOneCell (ofHom f))
  let eg := F.map_comp p (opOneCell (ofHom g))
  let ec := congrArg F.map (congrArg opOneCell e)
  refine ⟨ef.symm.trans (ec.trans eg), ?_⟩
  calc
    _ = eqToHom ef.symm ≫ eqToHom ec ≫ eqToHom eg := by
      rw [hmap]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rfl
    _ = _ := by simp only [eqToHom_trans]

private abbrev pointComparison : of A ⟶ diagrams K (𝟙_ SSet.{v}) A :=
  ofHom ((unit A).restrict (K.cotensor (𝟙_ SSet.{v}) A) (𝟙 _))

private theorem constant_factor :
    constant K J A = pointComparison K A ≫ (weight K A).map (ofHom (toUnit J).op) := by
  have h : (K.cotensor J A).diagonal = (unit A).restrict (K.cotensor (𝟙_ SSet.{v}) A) (𝟙 _) ≫
      (K.cotensor (𝟙_ SSet.{v}) A).restrict (K.cotensor J A) (toUnit J) :=
    (congrArg ((unit A).restrict (K.cotensor J A)) (Category.comp_id (toUnit J)).symm).trans
      ((K.cotensor J A).restrict_comp (K.cotensor (𝟙_ SSet.{v}) A) (unit A) (toUnit J) (𝟙 _))
  rw [weightAction_map_diagramRestriction]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The restrictions of a shape 2-cell agree on constant diagrams, with the
source and target identified by the two diagonal squares. -/
theorem constant_restrictTwoCell {f g : I ⟶ J} (α : ofHom f ⟶ ofHom g) :
    constant K J A ◁ restrictTwoCell K A α =
      eqToHom ((constant_restriction K A f).symm.trans (constant_restriction K A g)) := by
  have h : ∃ e, constant K J A ◁ (weight K A).map₂ (opTwoCell α) = eqToHom e := by
    rw [constant_factor K A]
    obtain ⟨e, he⟩ := mapTwoCell_whisker_toUnit K A α
    refine ⟨(Strict.assoc _ _ _).trans
      ((congrArg (pointComparison K A ≫ ·) e).trans (Strict.assoc _ _ _).symm), ?_⟩
    simp only [comp_whiskerLeft, he, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      whiskerLeft_eqToHom, eqToHom_trans]
  obtain ⟨_, he⟩ := h
  simp only [restrictTwoCell, whiskerLeft_comp, whiskerLeft_eqToHom, he, eqToHom_trans]

/-- The diagonal square for two successive restrictions. -/
theorem constant_restriction_comp (k : I ⟶ J) (l : J ⟶ L) :
    constant K I A = constant K L A ≫ (restriction K A l ≫ restriction K A k) :=
  (constant_restriction K A (k ≫ l)).trans
    (congrArg (constant K L A ≫ ·) (restriction_comp K A k l))

variable {k : I ⟶ J} {r : J ⟶ I}

/-- The restriction adjunction is the image of the opposite shape adjunction
under the cotensor weight action, on the actual restriction maps. -/
def restrictionAdjunction (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    Bicategory.Adjunction (restriction K A r) (restriction K A k) :=
  transportRightAdjoint
    (transportLeftAdjoint ((weightAction (fun J ↦ K.cotensor J A)).mapAdjunction (opAdjunction a))
      (eqToIso (weightAction_map_diagramRestriction K r).symm))
    (eqToIso (weightAction_map_diagramRestriction K k).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The unit is the restricted shape unit, with the identity and composite
endpoints identified. -/
theorem restrictionAdjunction_unit (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    (restrictionAdjunction K A a).unit = eqToHom (restriction_id (I := I) K A).symm ≫
      restrictTwoCell K A (f := 𝟙 I) (g := k ≫ r) a.unit ≫ eqToHom (restriction_comp K A k r) := by
  simp only [restrictionAdjunction, transportRightAdjoint, transportLeftAdjoint,
    StrictPseudofunctor.mapAdjunction_unit', opAdjunction_unit, restrictTwoCell,
    eqToIso.inv, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The counit is the restricted shape counit, with the composite and identity
endpoints identified. -/
theorem restrictionAdjunction_counit (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    (restrictionAdjunction K A a).counit = eqToHom (restriction_comp K A r k).symm ≫
      restrictTwoCell K A (f := r ≫ k) (g := 𝟙 J) a.counit ≫ eqToHom (restriction_id (I := J) K A) := by
  simp only [restrictionAdjunction, transportRightAdjoint, transportLeftAdjoint,
    StrictPseudofunctor.mapAdjunction_counit', opAdjunction_counit, restrictTwoCell,
    eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- On the diagonal at the source weight the unit is the identity, with
endpoints identified by the right identity law and the two diagonal squares. -/
theorem constant_restrictionAdjunction_unit (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    constant K I A ◁ (restrictionAdjunction K A a).unit = eqToHom
      ((Strict.comp_id (constant K I A)).trans (constant_restriction_comp K A k r)) := by
  simp only [restrictionAdjunction_unit, whiskerLeft_comp, whiskerLeft_eqToHom,
    constant_restrictTwoCell, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- On the diagonal at the target weight the counit is the identity, with
endpoints identified by the two diagonal squares and the right identity law. -/
theorem constant_restrictionAdjunction_counit (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    constant K J A ◁ (restrictionAdjunction K A a).counit = eqToHom
      ((constant_restriction_comp K A r k).symm.trans (Strict.comp_id (constant K J A)).symm) := by
  simp only [restrictionAdjunction_counit, whiskerLeft_comp, whiskerLeft_eqToHom,
    constant_restrictTwoCell, eqToHom_trans]

end

end LeanFormalizations.InfinityCosmos.DiagramLimits
