module

public import LeanFormalizations.InfinityCosmos.CosmologicalHomotopyTwoCategory

import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Transport of adjunctions between fixed 1-cells

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 10.3.6(iii),
preservation and reflection for two given 1-cells. Local fullness lifts
the specified unit and counit after changing endpoints. Local faithfulness
reflects both triangle identities.

The triangle calculations adapt the zigzag arguments in Mathlib's
[`Bicategory/Adjunction/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L358-L401)
by Yuma Mizuno and Fernando Chu. Copyright (c) 2023 Yuma Mizuno.
All rights reserved. The adapted portion is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are
licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory
open scoped Simplicial

universe u v w u' v' w'

namespace LeanFormalizations

noncomputable section

namespace InfinityCosmos.HomotopyTwoCategory

section Reflection

variable {B : Type u} {D : Type u'} [Bicategory.{w, v} B] [Bicategory.{w', v'} D]
  (F : Pseudofunctor B D) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
  (hF : ∀ X Y, (F.mapFunctor X Y).FullyFaithful)
  (adj : Bicategory.Adjunction (F.map f) (F.map g))

/-- Lift a specified adjunction by local full faithfulness, keeping both
of the given 1-cells. -/
def liftAdjunction : Bicategory.Adjunction f g := by
  let η : 𝟙 a ⟶ f ≫ g :=
    (hF a a).preimage ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv)
  let ε : g ≫ f ⟶ 𝟙 b :=
    (hF b b).preimage ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv)
  have hη : F.map₂ η = (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv :=
    (hF a a).map_preimage _
  have hε : F.map₂ ε = (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv :=
    (hF b b).map_preimage _
  refine ⟨η, ε, ?_, ?_⟩
  · apply (hF a b).map_injective
    change F.map₂ (leftZigzag η ε) = F.map₂ ((λ_ f).hom ≫ (ρ_ f).inv)
    simp [leftZigzag, bicategoricalComp, F.map₂_iso_inv, hη, hε]
    have t := adj.left_triangle
    simp [leftZigzag, bicategoricalComp, -Bicategory.Adjunction.left_triangle] at t
    rw [reassoc_of% t]
  · apply (hF b a).map_injective
    change F.map₂ (rightZigzag η ε) = F.map₂ ((ρ_ g).hom ≫ (λ_ g).inv)
    simp [rightZigzag, bicategoricalComp, F.map₂_iso_inv, hη, hε]
    have t := adj.right_triangle
    simp [rightZigzag, bicategoricalComp, -Bicategory.Adjunction.right_triangle] at t
    rw [reassoc_of% t]

/-- The image of the lifted unit, with both endpoint comparisons. -/
theorem map₂_liftAdjunction_unit :
    F.map₂ (liftAdjunction F hF adj).unit =
      (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv :=
  (hF a a).map_preimage _

/-- The image of the lifted counit, with both endpoint comparisons. -/
theorem map₂_liftAdjunction_counit :
    F.map₂ (liftAdjunction F hF adj).counit =
      (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv :=
  (hF b b).map_preimage _

/-- Mapping the lifted adjunction recovers the specified adjunction. -/
theorem mapAdjunction_liftAdjunction :
    F.mapAdjunction (liftAdjunction F hF adj) = adj := by
  apply Bicategory.Adjunction.ext
  · rw [Pseudofunctor.mapAdjunction_unit, map₂_liftAdjunction_unit]
    simp
  · rw [Pseudofunctor.mapAdjunction_counit, map₂_liftAdjunction_counit]
    simp

/-- Faithfulness ensures that lifting the image returns the given
source adjunction, including its original unit and counit. -/
theorem liftAdjunction_mapAdjunction (s : Bicategory.Adjunction f g) :
    liftAdjunction F hF (F.mapAdjunction s) = s := by
  apply Bicategory.Adjunction.ext
  · apply (hF a a).map_injective
    change F.map₂ (liftAdjunction F hF (F.mapAdjunction s)).unit = F.map₂ s.unit
    rw [map₂_liftAdjunction_unit, Pseudofunctor.mapAdjunction_unit]
    simp
  · apply (hF b b).map_injective
    change F.map₂ (liftAdjunction F hF (F.mapAdjunction s)).counit = F.map₂ s.counit
    rw [map₂_liftAdjunction_counit, Pseudofunctor.mapAdjunction_counit]
    simp

end Reflection

end InfinityCosmos.HomotopyTwoCategory

open InfinityCosmos InfinityCosmos.HomotopyTwoCategory

namespace CosmologicalFunctor.IsBiequivalence

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  {K : InfinityCosmos C} {L : InfinityCosmos D} {F : CosmologicalFunctor K L}
  (hF : F.IsBiequivalence) {A B : HomotopyTwoCategory C} {f : A ⟶ B} {g : B ⟶ A}

/-- Local full faithfulness of the actual homotopy 2-functor. -/
def fullyFaithful_mapFunctor (X Y : HomotopyTwoCategory C) :
    (F.homotopyTwoFunctor.mapFunctor X Y).FullyFaithful := by
  let := hF.toHomotopyTwoCategory.localEquivalence X Y
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- Lift a target adjunction between the images of two fixed 1-cells
to an adjunction between those original 1-cells. -/
def reflectAdjunction
    (adj : Bicategory.Adjunction (F.homotopyTwoFunctor.map f) (F.homotopyTwoFunctor.map g)) :
    Bicategory.Adjunction f g :=
  liftAdjunction F.homotopyTwoFunctor.toPseudofunctor hF.fullyFaithful_mapFunctor adj

/-- Adjunction data on fixed 1-cells correspond bijectively under a
cosmological biequivalence. The forward map is Mathlib's `mapAdjunction`. -/
def adjunctionEquiv (f : A ⟶ B) (g : B ⟶ A) :
    Bicategory.Adjunction f g ≃
      Bicategory.Adjunction (F.homotopyTwoFunctor.map f) (F.homotopyTwoFunctor.map g) where
  toFun := F.homotopyTwoFunctor.mapAdjunction
  invFun := hF.reflectAdjunction
  left_inv := liftAdjunction_mapAdjunction F.homotopyTwoFunctor.toPseudofunctor
    hF.fullyFaithful_mapFunctor
  right_inv := mapAdjunction_liftAdjunction F.homotopyTwoFunctor.toPseudofunctor
    hF.fullyFaithful_mapFunctor

variable (adj : Bicategory.Adjunction (F.homotopyTwoFunctor.map f) (F.homotopyTwoFunctor.map g))

/-- The whole reflected adjunction maps to the given target adjunction. -/
theorem mapAdjunction_reflectAdjunction :
    F.homotopyTwoFunctor.mapAdjunction (hF.reflectAdjunction adj) = adj :=
  (hF.adjunctionEquiv f g).apply_symm_apply adj

/-- Recovery of the given unit under the strict identity and composition comparisons. -/
theorem reflectAdjunction_unit :
    eqToHom (F.homotopyTwoFunctor.map_id A).symm ≫
      F.homotopyTwoFunctor.map₂ (hF.reflectAdjunction adj).unit ≫
        eqToHom (F.homotopyTwoFunctor.map_comp f g) = adj.unit := by
  rw [← StrictPseudofunctor.mapAdjunction_unit', hF.mapAdjunction_reflectAdjunction adj]

/-- Recovery of the given counit under the strict composition and identity comparisons. -/
theorem reflectAdjunction_counit :
    eqToHom (F.homotopyTwoFunctor.map_comp g f).symm ≫
      F.homotopyTwoFunctor.map₂ (hF.reflectAdjunction adj).counit ≫
        eqToHom (F.homotopyTwoFunctor.map_id B) = adj.counit := by
  rw [← StrictPseudofunctor.mapAdjunction_counit', hF.mapAdjunction_reflectAdjunction adj]

include hF in
/-- Riehl–Verity 10.3.6(iii), preservation and reflection for a fixed pair. -/
theorem nonempty_adjunction_iff (f : A ⟶ B) (g : B ⟶ A) :
    Nonempty (Bicategory.Adjunction f g) ↔ Nonempty
      (Bicategory.Adjunction (F.homotopyTwoFunctor.map f) (F.homotopyTwoFunctor.map g)) :=
  (hF.adjunctionEquiv f g).nonempty_congr

end CosmologicalFunctor.IsBiequivalence

namespace CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- The ordinary zero-row maps between the native objects are adjoint
exactly when the original maps of complete Segal spaces are. -/
theorem rowZero_nonempty_adjunction_iff {X Y : CompleteSegalSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ X) :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom g)) ↔ Nonempty
      (Bicategory.Adjunction (ofHom (rowZeroOnCompleteSegalSpaces.map f))
        (ofHom (rowZeroOnCompleteSegalSpaces.map g))) := by
  have h := rowZeroCosmologicalFunctor_isBiequivalence.nonempty_adjunction_iff (ofHom f) (ofHom g)
  change _ ↔ Nonempty (Bicategory.Adjunction
    (ofHom ((underlyingFunctor rowZeroNativeEnrichedFunctor).map f))
    (ofHom ((underlyingFunctor rowZeroNativeEnrichedFunctor).map g))) at h
  rw [rowZeroEnrichedUnderlying_map, rowZeroEnrichedUnderlying_map] at h
  exact h

/-- The ordinary coherent-nerve maps between the native objects are
adjoint exactly when the original maps of quasicategories are. -/
theorem coherentNerve_nonempty_adjunction_iff {X Y : SSet.QCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ X) :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom g)) ↔ Nonempty
      (Bicategory.Adjunction (ofHom (coherentNerveOnQCat.map f))
        (ofHom (coherentNerveOnQCat.map g))) := by
  have h := coherentNerveCosmologicalFunctor_isBiequivalence.nonempty_adjunction_iff
    (ofHom f) (ofHom g)
  change _ ↔ Nonempty (Bicategory.Adjunction
    (ofHom ((underlyingFunctor coherentNerveNativeEnrichedFunctor).map f))
    (ofHom ((underlyingFunctor coherentNerveNativeEnrichedFunctor).map g))) at h
  rw [coherentNerveEnrichedUnderlying_map, coherentNerveEnrichedUnderlying_map] at h
  exact h

-- The projection of the walking isomorphism to a point has an adjunction
-- whose unit has distinct endpoints. Lift its coherent-nerve image and
-- check both triangle identities and both prescribed image cells.
open SSet Limits in
example :
    let X : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let Y : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let f : X ⟶ Y := ObjectProperty.homMk (terminal.from coherentIso)
    let N := coherentNerveCosmologicalFunctor.{0}.homotopyTwoFunctor
    let hN := coherentNerveCosmologicalFunctor_isBiequivalence.{0}
    ∃ g : Y ⟶ X, ∃ s : Bicategory.Adjunction (ofHom f) (ofHom g),
      let t := N.mapAdjunction s
      let r := hN.reflectAdjunction t
      f ≫ g ≠ 𝟙 X ∧ r = s ∧
      eqToHom (N.map_id (of X)).symm ≫ N.map₂ r.unit ≫
        eqToHom (N.map_comp (ofHom f) (ofHom g)) = t.unit ∧
      eqToHom (N.map_comp (ofHom g) (ofHom f)).symm ≫ N.map₂ r.counit ≫
        eqToHom (N.map_id (of Y)) = t.counit ∧
      leftZigzag r.unit r.counit = (λ_ (ofHom f)).hom ≫ (ρ_ (ofHom f)).inv ∧
      rightZigzag r.unit r.counit = (ρ_ (ofHom g)).hom ≫ (λ_ (ofHom g)).inv := by
  intro X Y f N hN
  have hf : IsRepresentableEquivalence f :=
    (QCat.categoricalEquivalences_iff_representable f).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hf
  let g : Y ⟶ X := e.inv
  let s : Bicategory.Adjunction (ofHom f) (ofHom g) := e.adj
  let t := N.mapAdjunction s
  let r := hN.reflectAdjunction t
  refine ⟨g, s, ?_, (hN.adjunctionEquiv (ofHom f) (ofHom g)).symm_apply_apply s,
    hN.reflectAdjunction_unit t, hN.reflectAdjunction_counit t, r.left_triangle, r.right_triangle⟩
  intro h
  let : IsSplitMono f := IsSplitMono.mk' ⟨g, h⟩
  let p := (ObjectProperty.ι Quasicategory).map f
  have hinj : Function.Injective (p.app (Opposite.op ⦋0⦌)) :=
    (mono_iff_injective _).mp inferInstance
  have he : p.app _ coherentIso.x₀ = p.app _ coherentIso.x₁ := by
    apply yonedaEquiv.symm.injective
    exact terminal.hom_ext _ _
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (hinj he))

end CompleteSegalSpaces

end

end LeanFormalizations
