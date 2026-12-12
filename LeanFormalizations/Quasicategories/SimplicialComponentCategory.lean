/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Sources:
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/PiZero.lean#L166-L252
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialCategory/HomotopyCategory.lean#L68-L242
Changes: isolate the product section, scope instances and express the vertex
formulas directly on transported objects. Use the existing enriched functor
transport to prove strict functoriality and the ordinary criterion.
-/
module

public import LeanFormalizations.Quasicategories.EnrichedJoinTransport
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Equivalence

/-!
# The ordinary component category of a simplicial category

For HTT Definition 1.2.10.1 (p. 43), essential surjectivity uses the ordinary
homotopy category. Its arrows are components of the original hom simplicial sets.
The ordinary equivalence criterion here tests bijectivity on these components.
Full faithfulness in HTT tests isomorphisms on whole hom objects in H.

The product equivalence and monoidal structure adapt the [Tau Ceti contributors'
PiZero.lean](https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/PiZero.lean#L166-L252),
under Apache-2.0 in `LICENSES/TauCeti-Apache-2.0.txt`. Compare their
[homotopy category](https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialCategory/HomotopyCategory.lean#L68-L242).
Here the functor on components is the existing change of enrichment followed
by Mathlib's identification of Type-enriched and ordinary functors.
-/

public section

open CategoryTheory EnrichedCategory SSet
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories.SimplicialComponents

noncomputable section

section Prod

open Limits MonoidalCategory CartesianMonoidalCategory

variable (X Y : SSet.{u})

/-- The connected components of a product of simplicial sets are the pairs of connected components
of the factors. -/
def π₀ProdEquiv : π₀ (X ⊗ Y) ≃ π₀ X × π₀ Y where
  toFun c := (mapπ₀ (fst X Y) c, mapπ₀ (snd X Y) c)
  invFun c := π₀.lift (fun x ↦ π₀.lift (fun y ↦ π₀.mk (X := X ⊗ Y) (x, y))
      (fun _ _ e ↦ π₀.sound (Edge.mk ((Edge.id x).edge, e.edge)
        (Prod.ext (Edge.id x).src_eq e.src_eq) (Prod.ext (Edge.id x).tgt_eq e.tgt_eq))) c.2)
    (fun _ _ e ↦ by
      induction c.2 using π₀.rec with | mk y => ?_
      exact π₀.sound (Edge.mk (e.edge, (Edge.id y).edge)
        (Prod.ext e.src_eq (Edge.id y).src_eq) (Prod.ext e.tgt_eq (Edge.id y).tgt_eq))) c.1
  left_inv c := by
    induction c using π₀.rec with | mk z => rfl
  right_inv c := by
    obtain ⟨a, b⟩ := c
    induction a using π₀.rec with | mk x => ?_
    induction b using π₀.rec with | mk y => rfl

/-- The component of a vertex of a product is the pair of components of its coordinates. -/
@[simp]
lemma π₀ProdEquiv_mk (z : (X ⊗ Y) _⦋0⦌) :
    π₀ProdEquiv X Y (π₀.mk z) = (π₀.mk z.1, π₀.mk z.2) :=
  (rfl)

/-- A pair of components is the component of the pair of their representatives. -/
@[simp]
lemma π₀ProdEquiv_symm_mk (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (π₀ProdEquiv X Y).symm (π₀.mk x, π₀.mk y) = π₀.mk (X := X ⊗ Y) (x, y) :=
  (rfl)

/-- The comparison map `π₀ (X ⊗ Y) ⟶ π₀ X ⊗ π₀ Y` is an isomorphism. -/
local instance isIso_prodComparison_π₀Functor :
    IsIso (CartesianMonoidalCategory.prodComparison π₀Functor X Y) := by
  rw [isIso_iff_bijective]
  have : ⇑(ConcreteCategory.hom (CartesianMonoidalCategory.prodComparison π₀Functor X Y)) =
      π₀ProdEquiv X Y := by
    funext c
    induction c using π₀.rec
    rfl
  exact this ▸ (π₀ProdEquiv X Y).bijective

/-- The terminal simplicial set has a single connected component. -/
local instance isIso_terminalComparison_π₀Functor :
    IsIso (CartesianMonoidalCategory.terminalComparison π₀Functor.{u}) := by
  rw [isIso_iff_bijective]
  refine ⟨fun a b _ ↦ ?_, fun _ ↦ ⟨π₀.mk PUnit.unit, rfl⟩⟩
  induction a using π₀.rec
  induction b using π₀.rec
  rfl

/-- Taking connected components preserves finite products of simplicial sets. -/
scoped instance preservesFiniteProducts : PreservesFiniteProducts π₀Functor.{u} :=
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison π₀Functor.{u}
  have := preservesLimit_empty_of_isIso_terminalComparison π₀Functor.{u}
  have := preservesLimitsOfShape_pempty_of_preservesTerminal π₀Functor.{u}
  .of_preserves_binary_and_terminal _

/-- The functor of connected components is monoidal for the Cartesian monoidal structures. -/
scoped instance monoidal : π₀Functor.{u}.Monoidal := .ofChosenFiniteProducts _

/-- The terminal simplicial set has at most one connected component. -/
local instance : Subsingleton (π₀ (𝟙_ SSet.{u})) where
  allEq a b := by
    induction a using π₀.rec
    induction b using π₀.rec
    rfl

/-- The unit of `π₀Functor` is the unique component of the terminal simplicial set. -/
@[simp]
lemma ε_π₀Functor_apply (x : 𝟙_ (Type u)) :
    Functor.LaxMonoidal.ε π₀Functor.{u} x = π₀.mk (X := 𝟙_ SSet.{u}) PUnit.unit :=
  Subsingleton.elim (α := π₀ (𝟙_ SSet.{u})) _ _

/-- The tensorator of `π₀Functor` sends a pair of components to the component of the pair. -/
@[simp]
lemma μ_π₀Functor_mk (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    Functor.LaxMonoidal.μ π₀Functor X Y (π₀.mk x, π₀.mk y) = π₀.mk (X := X ⊗ Y) (x, y) := by
  -- Both sides of `lift_μ` unfold, at the component of `(x, y)`, to the two sides of the goal.
  exact ConcreteCategory.congr_hom (Functor.Monoidal.lift_μ π₀Functor (fst X Y) (snd X Y))
    (π₀.mk (X := X ⊗ Y) (x, y))

end Prod

/-- The original objects with connected components as morphisms. -/
@[expose] def ComponentCategory (C : Type v) := TransportEnrichment π₀Functor.{u} C

variable {C : Type v} {D : Type w}
  [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]

instance : Category.{u} (ComponentCategory.{u} C) :=
  categoryOfEnrichedCategoryType (TransportEnrichment π₀Functor.{u} C)

/-- Regard an object of a simplicial category as an object of its component category. -/
@[expose] def of (x : C) : ComponentCategory.{u} C := x

/-- The identification of each hom with components of the original simplicial hom. -/
@[expose] def homEquiv (x y : C) : (of.{u} x ⟶ of.{u} y) ≃ π₀ (x ⟶[SSet.{u}] y) := Equiv.refl _

/-- The ordinary arrow represented by a vertex of a hom object. -/
@[expose] def homMk {x y : C} (f : (x ⟶[SSet.{u}] y) _⦋0⦌) : of.{u} x ⟶ of.{u} y := π₀.mk f

theorem homMk_surjective (x y : C) : Function.Surjective (homMk (x := x) (y := y)) :=
  π₀.mk_surjective

/-- The enriched unit vertex represents the ordinary identity. -/
theorem homMk_id (x : C) :
    homMk ((eId SSet.{u} x).app _ PUnit.unit) = 𝟙 (of.{u} x) := by
  change π₀.mk _ = mapπ₀ (eId SSet.{u} x) (Functor.LaxMonoidal.ε π₀Functor PUnit.unit)
  rw [ε_π₀Functor_apply, mapπ₀_mk]

/-- Composition of representatives uses the actual enriched composition. -/
theorem homMk_comp {x y z : C} (f : (x ⟶[SSet.{u}] y) _⦋0⦌) (g : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    homMk f ≫ homMk g = homMk ((eComp SSet.{u} x y z).app _ (f, g)) := by
  change mapπ₀ (eComp SSet.{u} x y z)
    (Functor.LaxMonoidal.μ π₀Functor _ _ (π₀.mk f, π₀.mk g)) = π₀.mk _
  rw [μ_π₀Functor_mk]
  exact mapπ₀_mk _ _

/-- The ordinary action of a simplicial functor on components. -/
@[expose] def componentFunctor (F : EnrichedFunctor SSet.{u} C D) :
    ComponentCategory.{u} C ⥤ ComponentCategory.{u} D :=
  enrichedFunctorTypeEquivFunctor (C := TransportEnrichment π₀Functor.{u} C)
    (D := TransportEnrichment π₀Functor.{u} D) (enrichedFunctorTransport π₀Functor F)

variable (F : EnrichedFunctor SSet.{u} C D)

theorem componentFunctor_obj (x : C) : (componentFunctor F).obj (of x) = of (F.obj x) := rfl

theorem componentFunctor_map {x y : C} (a : of.{u} x ⟶ of.{u} y) :
    homEquiv (F.obj x) (F.obj y) ((componentFunctor F).map a) =
      mapπ₀ (F.map x y) (homEquiv x y a) := rfl

theorem componentFunctor_map_homMk {x y : C} (f : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    (componentFunctor F).map (homMk f) = homMk ((F.map x y).app _ f) := rfl

/-- Taking components sends the identity simplicial functor to the ordinary identity. -/
theorem componentFunctor_id :
    componentFunctor (EnrichedFunctor.id SSet.{u} C) = 𝟭 (ComponentCategory.{u} C) := by
  unfold componentFunctor
  rw [enrichedFunctorTransport_id]
  rfl

/-- The action on functors preserves composition on the nose. -/
theorem componentFunctor_comp {E : Type*} [EnrichedCategory SSet.{u} E]
    (G : EnrichedFunctor SSet.{u} D E) :
    componentFunctor (EnrichedFunctor.comp SSet.{u} F G) =
      componentFunctor F ⋙ componentFunctor G := by
  unfold componentFunctor
  rw [enrichedFunctorTransport_comp]
  rfl

/-- The ordinary full-faithfulness condition only sees the components of hom objects. -/
theorem fullyFaithful_iff :
    Nonempty (componentFunctor F).FullyFaithful ↔
      ∀ x y : C, Function.Bijective (mapπ₀ (F.map x y)) :=
  Functor.FullyFaithful.nonempty_iff_map_bijective _

/-- The ordinary equivalence criterion for the component functor. -/
theorem isEquivalence_iff :
    (componentFunctor F).IsEquivalence ↔
      (∀ x y : C, Function.Bijective (mapπ₀ (F.map x y))) ∧ (componentFunctor F).EssSurj := by
  constructor
  · intro h
    exact ⟨(fullyFaithful_iff F).1 ⟨.ofFullyFaithful _⟩, h.essSurj⟩
  · rintro ⟨h, hs⟩
    obtain ⟨ff⟩ := (fullyFaithful_iff F).2 h
    exact ⟨ff.faithful, ff.full, hs⟩

end
end LeanFormalizations.Quasicategories.SimplicialComponents
