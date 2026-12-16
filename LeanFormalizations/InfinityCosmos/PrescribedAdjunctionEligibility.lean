module

public import LeanFormalizations.InfinityCosmos.CosmologicalAdjunctionTransportCore

/-!
# Eligibility of prescribed adjunction cells

[DTT Phase III IV.8](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/fb9b3a011dc63a00c7121a85eb914b99ef1d7340/okf/blueprint/directed-type-theory/04-applications.md)
uses the homotopy 2-category criterion of
[Phase II 3a I §4](https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68).
A simplicially enriched functor preserves and reflects the existence of
adjunctions with a prescribed unit, counit, or both at once. Only the
four homs on the fixed objects are used.

The endpoint formulas are those of Mathlib's
[`StrictPseudofunctor.mapAdjunction`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L388-L401)
by Yuma Mizuno and Fernando Chu (Apache-2.0, copyright (c) 2023 Yuma Mizuno).
-/

public section

open CategoryTheory Bicategory SimplicialCategory
open scoped Simplicial

universe v u w

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D) {X Y : C} {f : of X ⟶ of Y} {g : of Y ⟶ of X}

local notation "G" => mapEnriched F

/-- The image of a candidate unit with the identity and composition endpoints
identified by the strict 2-functor laws. -/
@[expose] def mapEnrichedUnit (η : 𝟙 (of X) ⟶ f ≫ g) :
    𝟙 ((G).obj (of X)) ⟶ (G).map f ≫ (G).map g :=
  eqToHom ((G).map_id (of X)).symm ≫ (G).map₂ η ≫ eqToHom ((G).map_comp f g)

/-- The image of a candidate counit with the composition and identity endpoints
identified by the strict 2-functor laws. -/
@[expose] def mapEnrichedCounit (ε : g ≫ f ⟶ 𝟙 (of Y)) :
    (G).map g ≫ (G).map f ⟶ 𝟙 ((G).obj (of Y)) :=
  eqToHom ((G).map_comp g f).symm ≫ (G).map₂ ε ≫ eqToHom ((G).map_id (of Y))

private theorem mapEnrichedUnit_injective
    (h : ((G).mapFunctor (of X) (of X)).FullyFaithful) :
    Function.Injective (mapEnrichedUnit F (f := f) (g := g)) := by
  intro η η' p
  apply h.map_injective
  change (G).map₂ η = (G).map₂ η'
  simpa only [mapEnrichedUnit, cancel_epi, cancel_mono] using p

private theorem mapEnrichedCounit_injective
    (h : ((G).mapFunctor (of Y) (of Y)).FullyFaithful) :
    Function.Injective (mapEnrichedCounit F (f := f) (g := g)) := by
  intro ε ε' p
  apply h.map_injective
  change (G).map₂ ε = (G).map₂ ε'
  simpa only [mapEnrichedCounit, cancel_epi, cancel_mono] using p

private def fullyFaithful_mapEnriched (P Q : C)
    [SSet.Quasicategory (sHom P Q)] [SSet.Quasicategory (sHom (F.obj P) (F.obj Q))]
    (h : SSet.categoricalEquivalences (F.map P Q)) :
    ((G).mapFunctor (of P) (of Q)).FullyFaithful := by
  let := isEquivalence_mapEnriched_mapFunctor F P Q h
  exact Functor.FullyFaithful.ofFullyFaithful _

variable [SSet.Quasicategory (sHom X X)] [SSet.Quasicategory (sHom X Y)]
  [SSet.Quasicategory (sHom Y X)] [SSet.Quasicategory (sHom Y Y)]
  [SSet.Quasicategory (sHom (F.obj X) (F.obj X))] [SSet.Quasicategory (sHom (F.obj X) (F.obj Y))]
  [SSet.Quasicategory (sHom (F.obj Y) (F.obj X))] [SSet.Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : SSet.categoricalEquivalences (F.map X X))
  (hXY : SSet.categoricalEquivalences (F.map X Y))
  (hYX : SSet.categoricalEquivalences (F.map Y X))
  (hYY : SSet.categoricalEquivalences (F.map Y Y))

/-- Lift a target adjunction to the original fixed 1-cells. -/
def liftEnrichedAdjunction (adj : Bicategory.Adjunction ((G).map f) ((G).map g)) :
    Bicategory.Adjunction f g :=
  liftAdjunctionOfFullyFaithful (G).toPseudofunctor
    (fullyFaithful_mapEnriched F X X hXX) (fullyFaithful_mapEnriched F X Y hXY)
    (fullyFaithful_mapEnriched F Y X hYX) (fullyFaithful_mapEnriched F Y Y hYY) adj

/-- Mapping the lift recovers the full target adjunction, including both
specified cells with their transported endpoints. -/
theorem mapAdjunction_liftEnrichedAdjunction
    (adj : Bicategory.Adjunction ((G).map f) ((G).map g)) :
    (G).mapAdjunction (liftEnrichedAdjunction F hXX hXY hYX hYY adj) = adj :=
  mapAdjunction_liftAdjunctionOfFullyFaithful (G).toPseudofunctor
    (fullyFaithful_mapEnriched F X X hXX) (fullyFaithful_mapEnriched F X Y hXY)
    (fullyFaithful_mapEnriched F Y X hYX) (fullyFaithful_mapEnriched F Y Y hYY) adj

private theorem liftEnrichedAdjunction_unit
    (adj : Bicategory.Adjunction ((G).map f) ((G).map g))
    (η : 𝟙 (of X) ⟶ f ≫ g) (h : adj.unit = mapEnrichedUnit F η) :
    (liftEnrichedAdjunction F hXX hXY hYX hYY adj).unit = η := by
  apply mapEnrichedUnit_injective F (fullyFaithful_mapEnriched F X X hXX)
  have hu := congrArg Bicategory.Adjunction.unit
    (mapAdjunction_liftEnrichedAdjunction F hXX hXY hYX hYY adj)
  simpa only [StrictPseudofunctor.mapAdjunction_unit', mapEnrichedUnit] using hu.trans h

private theorem liftEnrichedAdjunction_counit
    (adj : Bicategory.Adjunction ((G).map f) ((G).map g))
    (ε : g ≫ f ⟶ 𝟙 (of Y)) (h : adj.counit = mapEnrichedCounit F ε) :
    (liftEnrichedAdjunction F hXX hXY hYX hYY adj).counit = ε := by
  apply mapEnrichedCounit_injective F (fullyFaithful_mapEnriched F Y Y hYY)
  have hc := congrArg Bicategory.Adjunction.counit
    (mapAdjunction_liftEnrichedAdjunction F hXX hXY hYX hYY adj)
  simpa only [StrictPseudofunctor.mapAdjunction_counit', mapEnrichedCounit] using hc.trans h

include hXX hXY hYX hYY

/-- A prescribed unit belongs to an adjunction exactly when its image does. -/
theorem exists_adjunction_with_unit_iff (η : 𝟙 (of X) ⟶ f ≫ g) :
    (∃ adj : Bicategory.Adjunction f g, adj.unit = η) ↔
      ∃ adj : Bicategory.Adjunction ((G).map f) ((G).map g), adj.unit = mapEnrichedUnit F η := by
  constructor
  · rintro ⟨adj, h⟩
    exact ⟨(G).mapAdjunction adj, by rw [StrictPseudofunctor.mapAdjunction_unit', h]; rfl⟩
  · rintro ⟨adj, h⟩
    exact ⟨liftEnrichedAdjunction F hXX hXY hYX hYY adj,
      liftEnrichedAdjunction_unit F hXX hXY hYX hYY adj η h⟩

/-- A prescribed counit belongs to an adjunction exactly when its image does. -/
theorem exists_adjunction_with_counit_iff (ε : g ≫ f ⟶ 𝟙 (of Y)) :
    (∃ adj : Bicategory.Adjunction f g, adj.counit = ε) ↔
      ∃ adj : Bicategory.Adjunction ((G).map f) ((G).map g), adj.counit = mapEnrichedCounit F ε := by
  constructor
  · rintro ⟨adj, h⟩
    exact ⟨(G).mapAdjunction adj, by rw [StrictPseudofunctor.mapAdjunction_counit', h]; rfl⟩
  · rintro ⟨adj, h⟩
    exact ⟨liftEnrichedAdjunction F hXX hXY hYX hYY adj,
      liftEnrichedAdjunction_counit F hXX hXY hYX hYY adj ε h⟩

/-- A prescribed pair of cells belongs to one adjunction exactly when its
image belongs to one adjunction. -/
theorem exists_adjunction_with_unit_counit_iff
    (η : 𝟙 (of X) ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 (of Y)) :
    (∃ adj : Bicategory.Adjunction f g, adj.unit = η ∧ adj.counit = ε) ↔
      ∃ adj : Bicategory.Adjunction ((G).map f) ((G).map g),
        adj.unit = mapEnrichedUnit F η ∧ adj.counit = mapEnrichedCounit F ε := by
  constructor
  · rintro ⟨adj, hu, hc⟩
    refine ⟨(G).mapAdjunction adj, ?_, ?_⟩
    · rw [StrictPseudofunctor.mapAdjunction_unit', hu]
      rfl
    · rw [StrictPseudofunctor.mapAdjunction_counit', hc]
      rfl
  · rintro ⟨adj, hu, hc⟩
    exact ⟨liftEnrichedAdjunction F hXX hXY hYX hYY adj,
      liftEnrichedAdjunction_unit F hXX hXY hYX hYY adj η hu,
      liftEnrichedAdjunction_counit F hXX hXY hYX hYY adj ε hc⟩

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
