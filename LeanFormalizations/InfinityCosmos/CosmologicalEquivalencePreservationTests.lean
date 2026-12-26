/-
Copyright (c) 2026 Keima Akasaka (YonohaDomi). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanFormalizations.InfinityCosmos.CosmologicalEquivalencePreservation
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory Bicategory Enriched Opposite
open scoped Simplicial
open LeanFormalizations InfinityCosmos HomotopyTwoCategory

namespace LeanFormalizations.InfinityCosmos.CosmologicalEquivalencePreservationTests

universe u v w

section Generic

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    [SimplicialCategory C] [SimplicialCategory D]
    (K : InfinityCosmos C) (L : InfinityCosmos D)
    (F : EnrichedFunctor SSet.{v} C D) (G : CosmologicalFunctor K L)
    {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)

/-- The regression keeps the original two image maps and no local equivalence. -/
example (η : 𝟙 (of X) ≅ ofHom f ≫ ofHom g) (ε : ofHom g ≫ ofHom f ≅ 𝟙 (of Y)) :
    Nonempty (𝟙 (of ((underlyingFunctor F).obj X)) ≅
      ofHom ((underlyingFunctor F).map f) ≫ ofHom ((underlyingFunctor F).map g)) ∧
    Nonempty (ofHom ((underlyingFunctor F).map g) ≫ ofHom ((underlyingFunctor F).map f) ≅
      𝟙 (of ((underlyingFunctor F).obj Y))) :=
  mapEnrichedInversePair F η ε

example (hf : IsRepresentableEquivalence f) :
    IsRepresentableEquivalence ((underlyingFunctor F).map f) :=
  preservesRepresentableEquivalence_of_enriched K L F hf

example (hf : IsRepresentableEquivalence f) :
    IsRepresentableEquivalence ((underlyingFunctor G.enriched).map f) :=
  G.preservesRepresentableEquivalence hf

example (hp : K.isofibrations f) (hf : IsRepresentableEquivalence f) :
    L.isofibrations ((underlyingFunctor G.enriched).map f) ∧
      IsRepresentableEquivalence ((underlyingFunctor G.enriched).map f) :=
  G.preservesTrivialFibration hp hf

end Generic

section Moving

noncomputable section

/-- The two labels in an actual constant simplicial set. -/
private abbrev A : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (Bool : Type)

private def toggle : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- A genuine nonidentity isomorphism of simplicial sets, in every degree. -/
private def movingIso : A ≅ A :=
  (Functor.const SimplexCategoryᵒᵖ).mapIso toggle.toIso

private abbrev EId : EnrichedFunctor SSet.{0} SSet.{0} SSet.{0} :=
  EnrichedFunctor.id SSet.{0} SSet.{0}

private theorem underlyingIdentity_map {U V : SSet.{0}} (f : U ⟶ V) :
    (underlyingFunctor EId).map f = f := by
  change (eHomEquiv SSet.{0}).symm ((eHomEquiv SSet.{0} f) ≫ 𝟙 _) = f
  rw [Category.comp_id, Equiv.symm_apply_apply]

example : ((underlyingFunctor EId).map movingIso.hom).app (op ⦋0⦌) false = true := by
  calc
    _ = movingIso.hom.app (op ⦋0⦌) false :=
      congrArg (fun k : A ⟶ A => k.app (op ⦋0⦌) false) (underlyingIdentity_map movingIso.hom)
    _ = true := rfl

example : ((underlyingFunctor EId).map movingIso.inv).app (op ⦋1⦌) true = false := by
  calc
    _ = movingIso.inv.app (op ⦋1⦌) true :=
      congrArg (fun k : A ⟶ A => k.app (op ⦋1⦌) true) (underlyingIdentity_map movingIso.inv)
    _ = false := rfl

example : (underlyingFunctor EId).map movingIso.hom ≠ 𝟙 A := by
  intro h
  rw [underlyingIdentity_map] at h
  have he : true = false := congrArg (fun k : A ⟶ A => k.app (op ⦋0⦌) false) h
  exact (by decide : true ≠ false) he

/-- This is an actual test of the stronger inverse-pair mapper on the
simplicially enriched category of simplicial sets, with both real image
maps. The preceding generic tests separately check the original
cosmological-functor hypothesis. -/
example :
    Nonempty (𝟙 (of A) ≅
      ofHom ((underlyingFunctor EId).map movingIso.hom) ≫
      ofHom ((underlyingFunctor EId).map movingIso.inv)) ∧
    Nonempty (ofHom ((underlyingFunctor EId).map movingIso.inv) ≫
      ofHom ((underlyingFunctor EId).map movingIso.hom) ≅ 𝟙 (of A)) :=
  mapEnrichedInversePair EId (f := movingIso.hom) (g := movingIso.inv)
    (eqToIso movingIso.hom_inv_id.symm) (eqToIso movingIso.inv_hom_id)

end

end Moving

end LeanFormalizations.InfinityCosmos.CosmologicalEquivalencePreservationTests
