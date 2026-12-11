module

public import LeanFormalizations.InfinityCosmos.SimplicialCotensorMaps
public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalPullbacks
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal

/-!
# Infinity-cosmoi

The structure collects the quasicategorical enrichment, chosen
isofibrations, cosmological limits and closure conditions of
Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.1.
The Leibniz map is the one induced by the simplicial cotensor
evaluation maps.
-/

@[expose] public section

open CategoryTheory Enriched Limits MorphismProperty Opposite SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations
open InfinityCosmos

/-- An ∞-cosmos in Riehl–Verity's sense, with small products indexed in
the simplicial hom universe. The cotensors and the isofibration class
are explicit choices. -/
structure InfinityCosmos (C : Type u) [Category.{v} C] [SimplicialCategory C] where
  /-- The distinguished class of ordinary morphisms. -/
  isofibrations : MorphismProperty C
  /-- The actual enriched homs are quasicategories. -/
  functorSpaceQuasicategory (A B : C) : SSet.Quasicategory (sHom A B)
  /-- A conical terminal object. -/
  terminal : HasConicalTerminal SSet.{v} C
  /-- Conical products indexed by a small type. -/
  products (J : Type v) : HasConicalLimitsOfShape (Discrete J) SSet.{v} C
  /-- Conical pullbacks along isofibrations. -/
  pullback {X Y Z : C} (p : X ⟶ Z) (g : Y ⟶ Z) (hp : isofibrations p) :
    HasConicalPullback SSet.{v} p g
  /-- Conical inverse limits of countable isofibration towers. -/
  tower (F : ℕᵒᵖ ⥤ C)
    (h : ∀ n, isofibrations (F.map (homOfLE (Nat.le_succ n)).op)) : HasConicalLimit SSet.{v} F
  /-- Simplicial cotensors with their actual evaluation. -/
  cotensor (K : SSet.{v}) (X : C) : SimplicialCotensor K X
  /-- The distinguished class contains isomorphisms. -/
  isofibration_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : isofibrations f
  /-- Maps to a terminal object are isofibrations. -/
  isofibration_to_terminal {X T : C} (hT : IsTerminal T) (f : X ⟶ T) : isofibrations f
  /-- Isofibrations are closed under composition. -/
  isofibration_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : isofibrations f) (hg : isofibrations g) : isofibrations (f ≫ g)
  /-- Products of isofibrations are isofibrations. -/
  isofibration_piMap {J : Type v} {X Y : J → C} [HasProduct X] [HasProduct Y]
    (f : ∀ j, X j ⟶ Y j) (h : ∀ j, isofibrations (f j)) : isofibrations (Limits.Pi.map f)
  /-- Pullback preserves isofibrations. -/
  isofibration_of_isPullback {P X Y Z : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (hf : isofibrations f) : isofibrations b
  /-- The limit projection to stage zero is an isofibration, as in
Riehl–Verity, C.1.1, footnote 2. -/
  isofibration_towerProjection (F : ℕᵒᵖ ⥤ C) [HasLimit F]
    (h : ∀ n, isofibrations (F.map (homOfLE (Nat.le_succ n)).op)) :
    isofibrations (limit.π F (op 0))
  /-- The conical pullback defining the target of the Leibniz map. -/
  leibnizPullback {K L : SSet.{v}} (i : K ⟶ L) [Mono i] {X Y : C} (f : X ⟶ Y)
    (hf : isofibrations f) : HasConicalPullback SSet.{v}
      ((cotensor K X).postcompose (cotensor K Y) f) ((cotensor L Y).restrict (cotensor K Y) i)
  /-- Leibniz cotensors by monomorphisms preserve isofibrations. -/
  isofibration_leibnizMap {K L : SSet.{v}} (i : K ⟶ L) [Mono i] {X Y : C} (f : X ⟶ Y)
    (hf : isofibrations f) :
    letI : HasPullback ((cotensor K X).postcompose (cotensor K Y) f)
        ((cotensor L Y).restrict (cotensor K Y) i) := (leibnizPullback i f hf).toHasLimit
    isofibrations ((cotensor L X).leibnizMap (cotensor K X) (cotensor L Y) (cotensor K Y) i f)
  /-- Every simplicial representable preserves isofibrations. -/
  representable_isofibration (A : C) {X Y : C} {f : X ⟶ Y} (hf : isofibrations f) :
    SSet.quasicategoryIsofibrations ((eCoyoneda SSet.{v} A).map f)

end LeanFormalizations
