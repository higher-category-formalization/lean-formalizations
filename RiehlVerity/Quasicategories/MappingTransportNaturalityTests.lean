module

import RiehlVerity.Quasicategories.MappingTransportNaturality
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory SimplicialCategory SSet Opposite
open scoped Simplicial

universe v

namespace LeanFormalizations.MappingTransportNaturalityTests

open Quasicategories MappingTransport InfinityCosmos CompleteSegalSpaces

noncomputable section

private abbrev fiber {X : SSet.{v}} (p q : coherentIso.{v} ⟶ X) (z : coherentIso.{v} _⦋0⦌) :=
  cylinderMappingFiber (p.app _ z) (q.app _ z)

private def Compatible {X Y : SSet.{v}} (f : X ⟶ Y) (p q : coherentIso.{v} ⟶ X) : Prop :=
  ∃ (a : fiber p q coherentIso.x₀ ⟶ fiber p q coherentIso.x₁)
    (b : fiber (p ≫ f) (q ≫ f) coherentIso.x₀ ⟶ fiber (p ≫ f) (q ≫ f) coherentIso.x₁),
    HasSimplicialHomotopyInverse a ∧ HasSimplicialHomotopyInverse b ∧
    Nonempty (SSet.Homotopy
      (a ≫ cylinderMappingFiberMap f (p.app _ coherentIso.x₁) (q.app _ coherentIso.x₁))
      (cylinderMappingFiberMap f (p.app _ coherentIso.x₀) (q.app _ coherentIso.x₀) ≫ b))

theorem compatible {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (p q : coherentIso.{v} ⟶ X) : Compatible f p q := by
  obtain ⟨a, ha, h⟩ := naturalTransport p q
  obtain ⟨b, hb, H, h₀, h₁⟩ := h f
  exact ⟨a, b, ha, hb, ⟨homotopyOfCoherentCylinder H h₀ h₁⟩⟩

-- The two endpoints start together and end together at a different vertex.
-- The comparison identifies both vertices.
theorem collapse :
    let f : coherentIso.{0} ⟶ coherentIso.{0} := SSet.const coherentIso.x₀
    coherentIso.x₀.{0} ≠ coherentIso.x₁ ∧
      f.app _ coherentIso.x₀ = f.app _ coherentIso.x₁ ∧ Compatible f (𝟙 _) (𝟙 _) := by
  intro f
  refine ⟨?_, rfl, compatible _ _ _⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) h)

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance css (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance qcat (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

theorem row (X : CompleteSegalSpace.{v}) (p q : coherentIso.{v} ⟶ sHom X X) :
    Compatible (rowZeroNativeEnrichedFunctor.map X X) p q :=
  compatible _ _ _

theorem nerve (X : QCat.{v}) (p q : coherentIso.{v} ⟶ sHom X X) :
    Compatible (coherentNerveNativeEnrichedFunctor.map X X) p q :=
  compatible _ _ _

end

end LeanFormalizations.MappingTransportNaturalityTests
