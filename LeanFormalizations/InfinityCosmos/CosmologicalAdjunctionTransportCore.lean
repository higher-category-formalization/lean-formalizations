module

public import LeanFormalizations.InfinityCosmos.CosmologicalHomotopyTwoFunctor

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

section Pair

variable (hAA : (F.mapFunctor a a).FullyFaithful) (hAB : (F.mapFunctor a b).FullyFaithful)
  (hBA : (F.mapFunctor b a).FullyFaithful) (hBB : (F.mapFunctor b b).FullyFaithful)
  (adj : Bicategory.Adjunction (F.map f) (F.map g))

/-- Lift an adjunction on two fixed 1-cells using the four hom-functors
on their two endpoints. -/
def liftAdjunctionOfFullyFaithful : Bicategory.Adjunction f g := by
  let η : 𝟙 a ⟶ f ≫ g :=
    hAA.preimage ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv)
  let ε : g ≫ f ⟶ 𝟙 b :=
    hBB.preimage ((F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv)
  have hη : F.map₂ η = (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv :=
    hAA.map_preimage _
  have hε : F.map₂ ε = (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv :=
    hBB.map_preimage _
  refine ⟨η, ε, ?_, ?_⟩
  · apply hAB.map_injective
    change F.map₂ (leftZigzag η ε) = F.map₂ ((λ_ f).hom ≫ (ρ_ f).inv)
    simp [leftZigzag, bicategoricalComp, F.map₂_iso_inv, hη, hε]
    have t := adj.left_triangle
    simp [leftZigzag, bicategoricalComp, -Bicategory.Adjunction.left_triangle] at t
    rw [reassoc_of% t]
  · apply hBA.map_injective
    change F.map₂ (rightZigzag η ε) = F.map₂ ((ρ_ g).hom ≫ (λ_ g).inv)
    simp [rightZigzag, bicategoricalComp, F.map₂_iso_inv, hη, hε]
    have t := adj.right_triangle
    simp [rightZigzag, bicategoricalComp, -Bicategory.Adjunction.right_triangle] at t
    rw [reassoc_of% t]

/-- Mapping the lift recovers the target adjunction on the given image 1-cells. -/
theorem mapAdjunction_liftAdjunctionOfFullyFaithful :
    F.mapAdjunction (liftAdjunctionOfFullyFaithful F hAA hAB hBA hBB adj) = adj := by
  apply Bicategory.Adjunction.ext
  · rw [Pseudofunctor.mapAdjunction_unit,
      show F.map₂ (liftAdjunctionOfFullyFaithful F hAA hAB hBA hBB adj).unit =
        (F.mapId a).hom ≫ adj.unit ≫ (F.mapComp f g).inv from hAA.map_preimage _]
    simp
  · rw [Pseudofunctor.mapAdjunction_counit,
      show F.map₂ (liftAdjunctionOfFullyFaithful F hAA hAB hBA hBB adj).counit =
        (F.mapComp g f).hom ≫ adj.counit ≫ (F.mapId b).inv from hBB.map_preimage _]
    simp

end Pair

variable (hF : ∀ X Y, (F.mapFunctor X Y).FullyFaithful)
  (adj : Bicategory.Adjunction (F.map f) (F.map g))

/-- Lift a specified adjunction by local full faithfulness, keeping both
of the given 1-cells. -/
def liftAdjunction : Bicategory.Adjunction f g :=
  liftAdjunctionOfFullyFaithful F (hF a a) (hF a b) (hF b a) (hF b b) adj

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
    F.mapAdjunction (liftAdjunction F hF adj) = adj :=
  mapAdjunction_liftAdjunctionOfFullyFaithful F (hF a a) (hF a b) (hF b a) (hF b b) adj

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

end

end LeanFormalizations
