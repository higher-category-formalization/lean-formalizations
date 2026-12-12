module

public import LeanFormalizations.CompleteSegalSpaces.RowZeroIsofibrations
public import LeanFormalizations.InfinityCosmos.SmotheringAdjunctions

/-!
# Terminal elements over a base

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 3.6.8 (terminal
case), Lemma 3.6.9 and Definition B.4.1. Strictify the ambient right
adjoint, then lift the strict slice adjunction with a prescribed counit.
Conversely, the strict slice condition forces every 2-cell into the
identity projection to be an identity after identifying endpoints.
The resulting existence criterion gives the zero-row and coherent-nerve
comparisons without transporting any choices of terminal elements.

The argument uses Mathlib's
[whiskering by an identity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L93-L105)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strict bicategory equations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno),
[mapping of equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Prelax.lean#L201-L207)
by Yuma Mizuno and Calle Sönne (copyright (c) 2024 Calle Sönne), and
[mapping of adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L374-L401)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations

noncomputable section

namespace InfinityCosmos

namespace StrictSlice

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
    {P : MorphismProperty D} {B : D} {X : StrictSlice P B}
    {hi : P (𝟙 B)} {f g : X ⟶ mk (𝟙 B) hi}

/-- Any two strict triangles into the identity projection agree. -/
theorem hom_eq_to_identity (f g : X ⟶ mk (𝟙 B) hi) : f = g := by
  apply hom_ext
  exact (Strict.comp_id _).symm.trans (((triangle f).trans (triangle g).symm).trans
    (Strict.comp_id _))

/-- Every 2-cell between triangles into the identity projection is the
identity under the equality of the triangles. -/
theorem cell_eq_to_identity (α : f ⟶ g) : α = eqToHom (hom_eq_to_identity f g) := by
  apply cell_ext
  rw [eqToHom_hom]
  have h := α.over
  change α.hom ▷ 𝟙 B = _ at h
  erw [whiskerRight_id, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso] at h
  apply (cancel_epi (eqToHom (Strict.comp_id f.left))).mp
  apply (cancel_mono (eqToHom (Strict.comp_id g.left).symm)).mp
  simp only [Category.assoc, eqToHom_trans]
  exact h

end StrictSlice

namespace Slice

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C}
  {B : C}

/-- The identity projection as an object of the enriched slice. -/
def identity (K : InfinityCosmos C) (B : C) : K.Slice B :=
  mk (𝟙 B) (K.isofibration_of_isIso (𝟙 B))

variable (p : K.Slice B)

/-- The canonical triangle from a projection to the identity over its base. -/
def toIdentity : p ⟶ identity K B :=
  homMk p.projection (Category.comp_id _)

theorem toIdentity_unique (f : p ⟶ identity K B) : f = p.toIdentity :=
  StrictSlice.hom_eq_to_identity (asMap (ofHom f)) (asMap (ofHom p.toIdentity))

/-- Definition 3.6.8, terminal case. The projection to the identity has a
right adjoint in the homotopy 2-category of the enriched slice. -/
def HasFiberedTerminal : Prop :=
  ∃ r : of (identity K B) ⟶ of p, Nonempty (Bicategory.Adjunction (ofHom p.toIdentity) r)

/-- A strict right adjoint right inverse defines a triangle in the slice. -/
def ofSection (s : StrictRightAdjointRightInverse (ofHom p.projection)) :
    identity K B ⟶ p :=
  homMk s.right s.isSection

theorem ofSection_toIdentity (s : StrictRightAdjointRightInverse (ofHom p.projection)) :
    p.ofSection s ≫ p.toIdentity = 𝟙 (identity K B) :=
  (toIdentity_unique _ _).trans (toIdentity_unique _ _).symm

/-- Lemma 3.6.9. Lift the specified invertible counit to obtain a strict
section and use it in both slices. The fibered adjunction has identity
counit under the section equation. Its comparison followed by forgetting
recovers the transport of the given adjunction. -/
theorem exists_fiberedTerminal {g : of B ⟶ of p.left}
    (adj : Bicategory.Adjunction (ofHom p.projection) g) [IsIso adj.counit] :
    ∃ (s : StrictRightAdjointRightInverse (ofHom p.projection)) (β : g ≅ s.right)
      (a : Bicategory.Adjunction (asMap (ofHom p.toIdentity)) (asMap (ofHom (p.ofSection s))))
      (b : Bicategory.Adjunction (ofHom p.toIdentity) (ofHom (p.ofSection s)))
      (h : p.ofSection s ≫ p.toIdentity = 𝟙 (identity K B)),
      whiskerRightIso β (ofHom p.projection) ≪≫ eqToIso s.isSection = asIso adj.counit ∧
      b.counit = eqToHom (show ofHom (p.ofSection s) ≫ ofHom p.toIdentity =
        𝟙 (of (identity K B)) from h) ∧
      (comparisonTwoFunctor K B).mapAdjunction b = a ∧
      (forgetSlice K B).map₂ a.unit = adj.unit ≫ ofHom p.projection ◁ β.hom ∧
      (forgetSlice K B).map₂ a.counit = eqToHom s.isSection ∧
      (forgetSlice K B).mapAdjunction a = s.adjunction ∧
      s.adjunction = transportRightAdjoint adj β.symm := by
  obtain ⟨s, β, a, h, hβ, hc, hu, he, ha, ht⟩ :=
    exists_strictSliceAdjunction K (p := p.projection) p.prop adj
  let t := identity K B
  have hs : ofHom (p.ofSection s) ≫ ofHom p.toIdentity = 𝟙 (of t) := h
  obtain ⟨b, hb, hm⟩ := exists_fiberedAdjunctionWithCounit (f := p.toIdentity)
    (g := p.ofSection s) a (eqToHom hs)
    ((eqToHom_map ((comparisonTwoFunctor K B).mapFunctor (of t) (of t)) hs).trans hc.symm)
  exact ⟨s, β, a, b, h, hβ, hb, hm, hu, he, ha, ht⟩

variable {r : of (identity K B) ⟶ of p}

/-- Every arrow from the identity projection is a strict section. -/
theorem isSection (r : of (identity K B) ⟶ of p) :
    ofHom (show identity K B ⟶ p from r).left ≫ ofHom p.projection = 𝟙 (of B) :=
  triangle (show identity K B ⟶ p from r)

/-- The comparison reflects invertibility of the counit for any such
fibered adjunction. -/
theorem isIso_fiberedCounit (b : Bicategory.Adjunction (ofHom p.toIdentity) r) :
    IsIso b.counit := by
  let t := of (identity K B)
  let F := (comparisonTwoFunctor K B).mapFunctor t t
  let : F.ReflectsIsomorphisms :=
    ((comparisonTwoFunctor_isSmothering K B).2.2.locally t t).reflectsIsomorphisms
  have : IsIso (F.map b.counit) := by
    rw [StrictSlice.cell_eq_to_identity (F.map b.counit)]
    exact (eqToIso (StrictSlice.hom_eq_to_identity _ _)).isIso_hom
  exact isIso_of_reflects_iso b.counit F

/-- The ambient adjunction obtained by comparing and then forgetting. -/
def ambientAdjunction (b : Bicategory.Adjunction (ofHom p.toIdentity) r) :
    Bicategory.Adjunction (ofHom p.projection) (ofHom (show identity K B ⟶ p from r).left) :=
  (forgetSlice K B).mapAdjunction ((comparisonTwoFunctor K B).mapAdjunction b)

/-- For any fibered adjunction to the projection, the ambient counit is
the identity under the section equation. -/
theorem ambientAdjunction_counit (b : Bicategory.Adjunction (ofHom p.toIdentity) r) :
    (p.ambientAdjunction b).counit = eqToHom (p.isSection r) := by
  let a := (comparisonTwoFunctor K B).mapAdjunction b
  change ((forgetSlice K B).mapAdjunction a).counit = _
  rw [StrictPseudofunctor.mapAdjunction_counit', StrictSlice.cell_eq_to_identity a.counit]
  erw [PrelaxFunctor.map₂_eqToHom, eqToHom_trans, eqToHom_trans]
  rfl

theorem isIso_ambientCounit (b : Bicategory.Adjunction (ofHom p.toIdentity) r) :
    IsIso (p.ambientAdjunction b).counit := by
  rw [p.ambientAdjunction_counit b]
  exact (eqToIso (p.isSection r)).isIso_hom

/-- Lemma 3.6.9. A terminal element over the base exists precisely when
the projection admits a right adjoint with invertible counit. -/
theorem hasFiberedTerminal_iff :
    p.HasFiberedTerminal ↔ HasRightAdjointRightInverse (ofHom p.projection) := by
  constructor
  · rintro ⟨r, ⟨b⟩⟩
    exact ⟨_, p.ambientAdjunction b, p.isIso_ambientCounit b⟩
  · rintro ⟨g, adj, hc⟩
    obtain ⟨s, _, _, b, _⟩ := p.exists_fiberedTerminal adj
    exact ⟨_, ⟨b⟩⟩

end Slice

end InfinityCosmos

namespace CompleteSegalSpaces

open InfinityCosmos InfinityCosmos.HomotopyTwoCategory

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- The zero row preserves and reflects existence of terminal elements
over the base for Reedy fibrations between complete Segal spaces. -/
theorem rowZero_hasFiberedTerminal_iff {X Y : CompleteSegalSpace.{u}}
    (p : X ⟶ Y) (hp : IsReedyFibration p.hom) :
    (Slice.mk (K := completeSegalSpaceInfinityCosmos) p hp).HasFiberedTerminal ↔
      (Slice.mk (K := quasicategoryInfinityCosmos) (rowZeroOnCompleteSegalSpaces.map p)
        (rowZeroOnCompleteSegalSpaces_map_quasicategoryIsofibrations p hp)).HasFiberedTerminal := by
  rw [Slice.hasFiberedTerminal_iff, Slice.hasFiberedTerminal_iff]
  exact rowZero_hasRightAdjointRightInverse_iff p

/-- The coherent nerve preserves and reflects existence of terminal
elements over the base for isofibrations of quasicategories. -/
theorem coherentNerve_hasFiberedTerminal_iff {X Y : SSet.QCat.{u}}
    (p : X ⟶ Y) (hp : SSet.quasicategoryIsofibrations p.hom) :
    (Slice.mk (K := quasicategoryInfinityCosmos) p hp).HasFiberedTerminal ↔
      (Slice.mk (K := completeSegalSpaceInfinityCosmos) (coherentNerveOnQCat.map p)
        (@coherentNerve_isReedyFibration_of_quasicategoryIsofibrations X.obj Y.obj
          Y.property _ hp)).HasFiberedTerminal := by
  rw [Slice.hasFiberedTerminal_iff, Slice.hasFiberedTerminal_iff]
  exact coherentNerve_hasRightAdjointRightInverse_iff p

end CompleteSegalSpaces

end

end LeanFormalizations
