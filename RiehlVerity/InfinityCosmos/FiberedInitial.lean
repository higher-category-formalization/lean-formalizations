module

public import RiehlVerity.InfinityCosmos.FiberedTerminal

/-!
# Initial elements over a base

[Riehl–Verity, *Elements of ∞-Category Theory*, Definition 3.6.8 and the
criterion immediately following it, p.95](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=109).

Dual to the terminal construction in `FiberedTerminal`. Lift the inverse
of the specified unit along the isofibration. The resulting section has
a normalized unit. The right triangle makes its counit a strict slice
cell, so one can lift the strict slice adjunction with the prescribed
unit. Existence can then be compared by the native model functors.

Mathlib [adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L49-L112)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno),
[strict bicategories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright 2022). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations

noncomputable section

namespace InfinityCosmos

namespace HomotopyTwoCategory

/-- A left adjoint section whose unit is the identity under the section equation. -/
structure StrictLeftAdjointRightInverse {D : Type u} [Bicategory.{w, v} D]
    {E B : D} (p : E ⟶ B) where
  left : B ⟶ E
  isSection : left ≫ p = 𝟙 B
  adjunction : Bicategory.Adjunction left p
  unit_eq : adjunction.unit = eqToHom isSection.symm

theorem StrictLeftAdjointRightInverse.counit_whiskerRight
    {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D] {E B : D}
    {p : E ⟶ B} (s : StrictLeftAdjointRightInverse p) :
    s.adjunction.counit ▷ p = eqToHom (show (p ≫ s.left) ≫ p = 𝟙 E ≫ p by
      rw [Strict.assoc, s.isSection, Strict.comp_id, Strict.id_comp]) := by
  have t := s.adjunction.right_triangle
  simp [rightZigzag, bicategoricalComp, s.unit_eq, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at t
  apply (cancel_epi (eqToHom (show p ≫ 𝟙 B = (p ≫ s.left) ≫ p by
    rw [Strict.assoc, s.isSection]))).1
  simpa only [eqToHom_trans] using t

theorem exists_strictLeftAdjointRightInverse
    {C : Type u} [Category.{v} C] [SimplicialCategory C] {E B : C} (K : InfinityCosmos C)
    {p : E ⟶ B} (hp : K.isofibrations p) {l : of B ⟶ of E}
    (adj : Bicategory.Adjunction l (ofHom p)) [IsIso adj.unit] :
    ∃ (s : StrictLeftAdjointRightInverse (ofHom p)) (β : l ≅ s.left),
      whiskerRightIso β (ofHom p) ≪≫ eqToIso s.isSection = (asIso adj.unit).symm ∧
      s.adjunction = transportLeftAdjoint adj β.symm ∧
      s.adjunction.counit = ofHom p ◁ β.inv ≫ adj.counit := by
  obtain ⟨i, h, β, hβ⟩ := exists_liftIso_of_isofibration K hp (asIso adj.unit).symm
  have hu : (transportLeftAdjoint adj β.symm).unit = eqToHom h.symm := by
    change adj.unit ≫ β.hom ▷ ofHom p = _
    have t : β.hom ▷ ofHom p ≫ eqToHom h = inv adj.unit := congrArg Iso.hom hβ
    apply (cancel_mono (eqToHom h)).1
    rw [Category.assoc, t]
    simp
  exact ⟨⟨i, h, transportLeftAdjoint adj β.symm, hu⟩, β, hβ, rfl, rfl⟩

end HomotopyTwoCategory

namespace Slice

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C}
  {B : C} (p : K.Slice B)

/-- Definition 3.6.8, initial case. The projection to the identity has a
left adjoint in the homotopy 2-category of the enriched slice. -/
def HasFiberedInitial : Prop :=
  ∃ l : of (identity K B) ⟶ of p, Nonempty (Bicategory.Adjunction l (ofHom p.toIdentity))

def ofInitialSection (s : StrictLeftAdjointRightInverse (ofHom p.projection)) :
    identity K B ⟶ p :=
  homMk s.left s.isSection

theorem ofInitialSection_toIdentity (s : StrictLeftAdjointRightInverse (ofHom p.projection)) :
    p.ofInitialSection s ≫ p.toIdentity = 𝟙 (identity K B) :=
  (toIdentity_unique _ _).trans (toIdentity_unique _ _).symm

/-- Lift the strict section, keeping its unit and counit as the underlying
cells of the strict slice adjunction. -/
def initialStrictAdjunction (s : StrictLeftAdjointRightInverse (ofHom p.projection)) :
    Bicategory.Adjunction (asMap (ofHom (p.ofInitialSection s))) (asMap (ofHom p.toIdentity)) where
  unit := ⟨s.adjunction.unit, by erw [s.unit_eq, eqToHom_whiskerRight]⟩
  counit := ⟨s.adjunction.counit, s.counit_whiskerRight⟩
  left_triangle := StrictSlice.cell_ext s.adjunction.left_triangle
  right_triangle := StrictSlice.cell_ext s.adjunction.right_triangle

theorem forget_initialStrictAdjunction (s : StrictLeftAdjointRightInverse (ofHom p.projection)) :
    (forgetSlice K B).mapAdjunction (p.initialStrictAdjunction s) = s.adjunction := by
  apply Bicategory.Adjunction.ext
  · rw [StrictPseudofunctor.mapAdjunction_unit']
    exact (Category.id_comp _).trans (Category.comp_id s.adjunction.unit)
  · rw [StrictPseudofunctor.mapAdjunction_counit']
    exact (Category.id_comp _).trans (Category.comp_id s.adjunction.counit)

/-- The initial analogue of Lemma 3.6.9. Lift to the actual enriched slice
with the specified identity unit. Comparison and forgetting recover the
adjunction transported along the lift of the original inverse unit. -/
theorem exists_fiberedInitial {l : of B ⟶ of p.left}
    (adj : Bicategory.Adjunction l (ofHom p.projection)) [IsIso adj.unit] :
    ∃ (s : StrictLeftAdjointRightInverse (ofHom p.projection)) (β : l ≅ s.left)
      (b : Bicategory.Adjunction (ofHom (p.ofInitialSection s)) (ofHom p.toIdentity))
      (h : p.ofInitialSection s ≫ p.toIdentity = 𝟙 (identity K B)),
      whiskerRightIso β (ofHom p.projection) ≪≫ eqToIso s.isSection = (asIso adj.unit).symm ∧
      b.unit = eqToHom (show 𝟙 (of (identity K B)) =
        ofHom (p.ofInitialSection s) ≫ ofHom p.toIdentity from h.symm) ∧
      (comparisonTwoFunctor K B).mapAdjunction b = p.initialStrictAdjunction s ∧
      (forgetSlice K B).mapAdjunction ((comparisonTwoFunctor K B).mapAdjunction b) =
        transportLeftAdjoint adj β.symm ∧
      s.adjunction.counit = ofHom p.projection ◁ β.inv ≫ adj.counit := by
  obtain ⟨s, β, hβ, ht, hc⟩ := exists_strictLeftAdjointRightInverse K (p := p.projection) p.prop adj
  have h := p.ofInitialSection_toIdentity s
  have hs : 𝟙 (of (identity K B)) = ofHom (p.ofInitialSection s) ≫ ofHom p.toIdentity := h.symm
  obtain ⟨b, hb, hm⟩ := exists_fiberedAdjunctionWithUnit (f := p.ofInitialSection s)
    (g := p.toIdentity) (p.initialStrictAdjunction s) (eqToHom hs) (by
      exact (eqToHom_map ((comparisonTwoFunctor K B).mapFunctor
        (of (identity K B)) (of (identity K B))) hs).trans
        (StrictSlice.cell_eq_to_identity (p.initialStrictAdjunction s).unit).symm)
  refine ⟨s, β, b, h, hβ, hb, hm, ?_, hc⟩
  rw [hm]
  exact (p.forget_initialStrictAdjunction s).trans ht

variable {l : of (identity K B) ⟶ of p}

/-- Forget a fibered adjunction through the strict slice comparison. -/
def ambientInitialAdjunction (b : Bicategory.Adjunction l (ofHom p.toIdentity)) :
    Bicategory.Adjunction (ofHom (show identity K B ⟶ p from l).left) (ofHom p.projection) :=
  (forgetSlice K B).mapAdjunction ((comparisonTwoFunctor K B).mapAdjunction b)

theorem ambientInitialAdjunction_unit (b : Bicategory.Adjunction l (ofHom p.toIdentity)) :
    (p.ambientInitialAdjunction b).unit = eqToHom (p.isSection l).symm := by
  let a := (comparisonTwoFunctor K B).mapAdjunction b
  change ((forgetSlice K B).mapAdjunction a).unit = _
  rw [StrictPseudofunctor.mapAdjunction_unit', StrictSlice.cell_eq_to_identity a.unit]
  erw [PrelaxFunctor.map₂_eqToHom, eqToHom_trans, eqToHom_trans]
  rfl

/-- The initial assertion after Definition 3.6.8, dual to the terminal criterion. -/
theorem hasFiberedInitial_iff :
    p.HasFiberedInitial ↔ HasLeftAdjointRightInverse (ofHom p.projection) := by
  constructor
  · rintro ⟨l, ⟨b⟩⟩
    refine ⟨_, p.ambientInitialAdjunction b, ?_⟩
    rw [p.ambientInitialAdjunction_unit b]
    exact (eqToIso (p.isSection l).symm).isIso_hom
  · rintro ⟨l, a, h⟩
    obtain ⟨s, _, b, _⟩ := p.exists_fiberedInitial a
    exact ⟨_, ⟨b⟩⟩

end Slice

end InfinityCosmos

namespace CompleteSegalSpaces

open InfinityCosmos InfinityCosmos.HomotopyTwoCategory

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- Zero row preserves and reflects the existence of initial elements over a base. -/
theorem rowZero_hasFiberedInitial_iff {X Y : CompleteSegalSpace.{u}}
    (p : X ⟶ Y) (hp : IsReedyFibration p.hom) :
    (Slice.mk (K := completeSegalSpaceInfinityCosmos) p hp).HasFiberedInitial ↔
      (Slice.mk (K := quasicategoryInfinityCosmos) (rowZeroOnCompleteSegalSpaces.map p)
        (rowZeroOnCompleteSegalSpaces_map_quasicategoryIsofibrations p hp)).HasFiberedInitial := by
  rw [Slice.hasFiberedInitial_iff, Slice.hasFiberedInitial_iff]
  exact rowZero_hasLeftAdjointRightInverse_iff p

/-- Coherent nerve preserves and reflects the existence of initial elements over a base. -/
theorem coherentNerve_hasFiberedInitial_iff {X Y : SSet.QCat.{u}}
    (p : X ⟶ Y) (hp : SSet.quasicategoryIsofibrations p.hom) :
    (Slice.mk (K := quasicategoryInfinityCosmos) p hp).HasFiberedInitial ↔
      (Slice.mk (K := completeSegalSpaceInfinityCosmos) (coherentNerveOnQCat.map p)
        (@coherentNerve_isReedyFibration_of_quasicategoryIsofibrations X.obj Y.obj
          Y.property _ hp)).HasFiberedInitial := by
  rw [Slice.hasFiberedInitial_iff, Slice.hasFiberedInitial_iff]
  exact coherentNerve_hasLeftAdjointRightInverse_iff p

end CompleteSegalSpaces

end

end LeanFormalizations
