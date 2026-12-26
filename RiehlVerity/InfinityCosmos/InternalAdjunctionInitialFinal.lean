module

public import RiehlVerity.InfinityCosmos.AdjunctionInitialFinal
public import RiehlVerity.InfinityCosmos.InternalConeRestriction
import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryProducts

/-!
# Left adjoints are initial and right adjoints are final for internal indexing

Riehl–Verity, *Elements of ∞-Category Theory*,
[Proposition 2.4.6](https://math.jhu.edu/~eriehl/elements.pdf#page=74).
Enriched precomposition carries an adjunction of internal indices to an
adjunction on the chosen diagram objects. Factoring the diagonal through the
power by a terminal object identifies the unit and counit on constant diagrams.
The absolute lifting criteria then give preservation and reflection for each
specified cone or cocone.

The diagonal calculations adapt
[`DiagramRestrictionAdjunction.lean`](https://github.com/higher-category-formalization/lean-formalizations/blob/dff9ac4cf2847e9f87b18e0c7334c48657943e64/LeanFormalizations/InfinityCosmos/DiagramRestrictionAdjunction.lean).
We use Mathlib's
[transport along a strict pseudofunctor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L374-L401)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno),
[whiskering under a pseudofunctor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Pseudofunctor.lean#L60-L68)
by Yuma Mizuno and Calle Sönne (copyright (c) 2022 Yuma Mizuno),
[the action of a prelax functor on equality cells](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Prelax.lean#L202-L205)
by Yuma Mizuno and Calle Sönne (copyright (c) 2024 Calle Sönne),
[bicategory whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L115)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strict bicategory whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L80)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and
[composition of equality cells](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L48-L64)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Bicategory

universe u v

namespace LeanFormalizations.InfinityCosmos.InternalAdjunctionInitialFinal

open HomotopyTwoCategory InternalDiagramRestriction InternalConeRestriction AbsoluteLifting

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
    {K : InfinityCosmos C} (S : CartesianClosed K) (A : C) {I J L T : C} (hT : IsTerminal T)

/-- The strict 2-functor given by enriched precomposition into the fixed target `A`. -/
abbrev powerAction :
    StrictPseudofunctor (HomotopyTwoCategory Cᵒᵖ) (HomotopyTwoCategory C) :=
  mapEnriched (SimplicialExponential.fixedTarget (fun B ↦ S.exponential B A))

/-- The image of an internal index 2-cell under enriched precomposition. -/
def restrictTwoCell {f g : I ⟶ J} (α : ofHom f ⟶ ofHom g) :
    restriction₂ S A f ⟶ restriction₂ S A g :=
  (powerAction S A).map₂ (opTwoCell α)

set_option backward.isDefEq.respectTransparency false in
private theorem mapTwoCell_whisker_terminal {f g : I ⟶ J} (α : ofHom f ⟶ ofHom g) :
    ∃ e, restriction₂ S A (hT.from J) ◁ restrictTwoCell S A α = eqToHom e := by
  let p := opOneCell (ofHom (hT.from J))
  let F := powerAction S A
  have e : ofHom f ≫ ofHom (hT.from J) = ofHom g ≫ ofHom (hT.from J) :=
    hT.hom_ext (f ≫ hT.from J) (g ≫ hT.from J)
  let := terminalTwoCellUnique K hT I (ofHom f ≫ ofHom (hT.from J))
    (ofHom g ≫ ofHom (hT.from J))
  have hα : α ▷ ofHom (hT.from J) = eqToHom e := Subsingleton.elim _ _
  have h : p ◁ opTwoCell α = eqToHom (congrArg opOneCell e) :=
    (opTwoCell_whiskerRight α (ofHom (hT.from J))).symm.trans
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

set_option backward.isDefEq.respectTransparency false in
/-- An internal index 2-cell acts by the equality cell on constants, with
endpoints given by the two constant-diagram squares. -/
theorem constant_restrictTwoCell {f g : I ⟶ J} (α : ofHom f ⟶ ofHom g) :
    constant₂ S hT J A ◁ restrictTwoCell S A α =
      eqToHom ((constant_restriction₂ S hT A f).symm.trans (constant_restriction₂ S hT A g)) := by
  obtain ⟨_, he⟩ := mapTwoCell_whisker_terminal S A hT α
  change (ofHom (terminalIso S hT A).inv ≫ restriction₂ S A (hT.from J)) ◁ _ = _
  simp only [comp_whiskerLeft, he, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_trans]

/-- The constant-diagram square for two successive internal restrictions. -/
theorem constant_restriction_comp (k : I ⟶ J) (l : J ⟶ L) :
    constant₂ S hT I A = constant₂ S hT L A ≫ (restriction₂ S A l ≫ restriction₂ S A k) :=
  (constant_restriction₂ S hT A (k ≫ l)).trans
    (congrArg (constant₂ S hT L A ≫ ·) (restriction_comp S A k l))

variable {k : I ⟶ J} {r : J ⟶ I}

/-- Enriched precomposition takes the opposite index adjunction to the
adjunction with left adjoint `A^r` and right adjoint `A^k`. -/
def restrictionAdjunction (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    Bicategory.Adjunction (restriction₂ S A r) (restriction₂ S A k) :=
  (powerAction S A).mapAdjunction (opAdjunction a)

set_option backward.isDefEq.respectTransparency false in
/-- The unit is the image of the index unit, with endpoints given by the
identity and composition laws for restriction. -/
theorem restrictionAdjunction_unit (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    (restrictionAdjunction S A a).unit =
      eqToHom (show 𝟙 (of (diagrams S I A)) = restriction₂ S A (𝟙 I) from
        (restriction_id S A).symm) ≫
      restrictTwoCell S A (f := 𝟙 I) (g := k ≫ r) a.unit ≫
      eqToHom (show restriction₂ S A (k ≫ r) = restriction₂ S A r ≫ restriction₂ S A k from
        restriction_comp S A k r) := by
  simp only [restrictionAdjunction, StrictPseudofunctor.mapAdjunction_unit', opAdjunction_unit,
    restrictTwoCell]

set_option backward.isDefEq.respectTransparency false in
/-- The counit is the image of the index counit, with endpoints given by the
composition and identity laws for restriction. -/
theorem restrictionAdjunction_counit (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    (restrictionAdjunction S A a).counit =
      eqToHom (show restriction₂ S A k ≫ restriction₂ S A r = restriction₂ S A (r ≫ k) from
        (restriction_comp S A r k).symm) ≫
      restrictTwoCell S A (f := r ≫ k) (g := 𝟙 J) a.counit ≫
      eqToHom (show restriction₂ S A (𝟙 J) = 𝟙 (of (diagrams S J A)) from
        restriction_id S A) := by
  simp only [restrictionAdjunction, StrictPseudofunctor.mapAdjunction_counit', opAdjunction_counit,
    restrictTwoCell]

set_option backward.isDefEq.respectTransparency false in
/-- On constant `I`-diagrams the unit is the equality cell obtained from the
right identity law and the two constant-diagram squares. -/
theorem constant_restrictionAdjunction_unit (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    constant₂ S hT I A ◁ (restrictionAdjunction S A a).unit = eqToHom
      ((Strict.comp_id (constant₂ S hT I A)).trans (constant_restriction_comp S A hT k r)) := by
  simp only [restrictionAdjunction_unit, whiskerLeft_comp, whiskerLeft_eqToHom,
    constant_restrictTwoCell, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- On constant `J`-diagrams the counit is the equality cell obtained from the
two constant-diagram squares and the right identity law. -/
theorem constant_restrictionAdjunction_counit (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    constant₂ S hT J A ◁ (restrictionAdjunction S A a).counit = eqToHom
      ((constant_restriction_comp S A hT r k).symm.trans (Strict.comp_id (constant₂ S hT J A)).symm) := by
  simp only [restrictionAdjunction_counit, whiskerLeft_comp, whiskerLeft_eqToHom,
    constant_restrictTwoCell, eqToHom_trans]

/-- Elements 2.4.6 for internal indexing. A left adjoint is initial. -/
theorem isInitial_of_leftAdjoint (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    IsInitial S hT k := by
  intro A D d s ρ
  exact isAbsKan_iff_restrictRight (restrictionAdjunction S A a)
    (constant_restriction₂ S hT A r).symm (constant_restrictionAdjunction_counit S A hT a)
    ρ (restrictedBase₂ S hT A k s)

/-- Elements 2.4.6 for internal indexing. A right adjoint is final. -/
theorem isFinal_of_rightAdjoint (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    IsFinal S hT r := by
  intro A D d s η
  exact isAbsKan_iff_restrictLeft (restrictionAdjunction S A a)
    (constant_restriction₂ S hT A k).symm (constant_restrictionAdjunction_unit S A hT a)
    η (restrictedBase₂ S hT A r s)

end

end LeanFormalizations.InfinityCosmos.InternalAdjunctionInitialFinal
