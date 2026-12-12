module

public import LeanFormalizations.InfinityCosmos.CosmologicalAdjunctionTransport

import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Creating adjoints along cosmological biequivalences

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 10.3.6(iii).
Given one source 1-cell and an adjunction for its image, choose a preimage
of the other adjoint by local essential surjectivity. Transport the two
specified cells along the resulting 2-isomorphism, then reflect this
adjunction on the fixed pair.

The triangle proofs use Mathlib's
[`Bicategory/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L335-L390)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno) and the zigzags in
[`Bicategory/Adjunction/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L48-L96)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0 (see
`LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory
open scoped Simplicial

universe u v w

namespace LeanFormalizations

noncomputable section

namespace InfinityCosmos.HomotopyTwoCategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
  (adj : Bicategory.Adjunction f g)

/-- Change the right adjoint along a 2-isomorphism into it. -/
def transportRightAdjoint {h : b ⟶ a} (e : h ≅ g) : Bicategory.Adjunction f h where
  unit := adj.unit ≫ f ◁ e.inv
  counit := e.hom ▷ f ≫ adj.counit
  left_triangle := by
    calc
      _ = leftZigzag adj.unit adj.counit := by simp [leftZigzag, bicategoricalComp]
      _ = _ := adj.left_triangle
  right_triangle := by
    calc
      _ = e.hom ▷ 𝟙 a ≫ rightZigzag adj.unit adj.counit ≫ 𝟙 b ◁ e.inv := by
        simp [rightZigzag, bicategoricalComp, -comp_whiskerLeft, -whiskerRight_comp,
          -whisker_assoc, -id_whiskerLeft, -whiskerRight_id]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          whisker_exchange adj.counit e.inv, ← associator_inv_naturality_left_assoc,
          whisker_exchange_assoc]
      _ = _ := by rw [adj.right_triangle]; simp

/-- Change the left adjoint along a 2-isomorphism into it. -/
def transportLeftAdjoint {h : a ⟶ b} (e : h ≅ f) : Bicategory.Adjunction h g where
  unit := adj.unit ≫ e.inv ▷ g
  counit := g ◁ e.hom ≫ adj.counit
  left_triangle := by
    calc
      _ = 𝟙 a ◁ e.hom ≫ leftZigzag adj.unit adj.counit ≫ e.inv ▷ 𝟙 b := by
        simp [leftZigzag, bicategoricalComp, -comp_whiskerLeft, -whiskerRight_comp,
          -whisker_assoc, -id_whiskerLeft, -whiskerRight_id]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          ← whisker_exchange e.inv adj.counit, ← associator_naturality_right_assoc,
          ← whisker_exchange_assoc]
      _ = _ := by rw [adj.left_triangle]; simp
  right_triangle := by
    calc
      _ = rightZigzag adj.unit adj.counit := by simp [rightZigzag, bicategoricalComp]
      _ = _ := adj.right_triangle

end InfinityCosmos.HomotopyTwoCategory

open InfinityCosmos InfinityCosmos.HomotopyTwoCategory

namespace CosmologicalFunctor

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  {K : InfinityCosmos C} {L : InfinityCosmos D} (F : CosmologicalFunctor K L)
  {A B : HomotopyTwoCategory C} {f : A ⟶ B} {g : B ⟶ A}

/-- A right adjoint to the given source 1-cell, together with an isomorphism
to the prescribed target right adjoint and the two comparison equations. -/
structure RightAdjointLift {g' : F.homotopyTwoFunctor.obj B ⟶ F.homotopyTwoFunctor.obj A}
    (adj : Bicategory.Adjunction (F.homotopyTwoFunctor.map f) g') where
  /-- The chosen source right adjoint. -/
  right : B ⟶ A
  /-- The adjunction with the original left adjoint. -/
  adjunction : Bicategory.Adjunction f right
  /-- The image of the chosen right adjoint is isomorphic to the given one. -/
  iso : F.homotopyTwoFunctor.map right ≅ g'
  /-- The image unit uses the inverse isomorphism on the right. -/
  map_unit : eqToHom (F.homotopyTwoFunctor.map_id A).symm ≫
    F.homotopyTwoFunctor.map₂ adjunction.unit ≫
      eqToHom (F.homotopyTwoFunctor.map_comp f right) =
        adj.unit ≫ F.homotopyTwoFunctor.map f ◁ iso.inv
  /-- The image counit uses the forward isomorphism on the left. -/
  map_counit : eqToHom (F.homotopyTwoFunctor.map_comp right f).symm ≫
    F.homotopyTwoFunctor.map₂ adjunction.counit ≫
      eqToHom (F.homotopyTwoFunctor.map_id B) =
        iso.hom ▷ F.homotopyTwoFunctor.map f ≫ adj.counit

/-- A left adjoint to the given source 1-cell, carrying the isomorphism
and the two comparisons with the specified target adjunction. -/
structure LeftAdjointLift {f' : F.homotopyTwoFunctor.obj A ⟶ F.homotopyTwoFunctor.obj B}
    (adj : Bicategory.Adjunction f' (F.homotopyTwoFunctor.map g)) where
  /-- The chosen source left adjoint. -/
  left : A ⟶ B
  /-- The adjunction with the original right adjoint. -/
  adjunction : Bicategory.Adjunction left g
  /-- The image of the chosen left adjoint is isomorphic to the given one. -/
  iso : F.homotopyTwoFunctor.map left ≅ f'
  /-- The image unit uses the inverse isomorphism on the left. -/
  map_unit : eqToHom (F.homotopyTwoFunctor.map_id A).symm ≫
    F.homotopyTwoFunctor.map₂ adjunction.unit ≫
      eqToHom (F.homotopyTwoFunctor.map_comp left g) =
        adj.unit ≫ iso.inv ▷ F.homotopyTwoFunctor.map g
  /-- The image counit uses the forward isomorphism on the right. -/
  map_counit : eqToHom (F.homotopyTwoFunctor.map_comp g left).symm ≫
    F.homotopyTwoFunctor.map₂ adjunction.counit ≫
      eqToHom (F.homotopyTwoFunctor.map_id B) =
        F.homotopyTwoFunctor.map g ◁ iso.hom ≫ adj.counit

variable {F} {f' : F.homotopyTwoFunctor.obj A ⟶ F.homotopyTwoFunctor.obj B}
  {g' : F.homotopyTwoFunctor.obj B ⟶ F.homotopyTwoFunctor.obj A}

/-- Mapping the lifted adjunction and changing the right adjoint back by
the specified isomorphism recovers the original target adjunction. -/
theorem RightAdjointLift.recover
    {adj : Bicategory.Adjunction (F.homotopyTwoFunctor.map f) g'}
    (r : F.RightAdjointLift adj) :
    transportRightAdjoint (F.homotopyTwoFunctor.mapAdjunction r.adjunction) r.iso.symm = adj := by
  apply Bicategory.Adjunction.ext
  · change (F.homotopyTwoFunctor.mapAdjunction r.adjunction).unit ≫
      F.homotopyTwoFunctor.map f ◁ r.iso.hom = adj.unit
    rw [StrictPseudofunctor.mapAdjunction_unit', r.map_unit]
    simp
  · change r.iso.inv ▷ F.homotopyTwoFunctor.map f ≫
      (F.homotopyTwoFunctor.mapAdjunction r.adjunction).counit = adj.counit
    rw [StrictPseudofunctor.mapAdjunction_counit', r.map_counit]
    simp

/-- Mapping the lifted adjunction and changing the left adjoint back by
the specified isomorphism recovers the original target adjunction. -/
theorem LeftAdjointLift.recover
    {adj : Bicategory.Adjunction f' (F.homotopyTwoFunctor.map g)}
    (l : F.LeftAdjointLift adj) :
    transportLeftAdjoint (F.homotopyTwoFunctor.mapAdjunction l.adjunction) l.iso.symm = adj := by
  apply Bicategory.Adjunction.ext
  · change (F.homotopyTwoFunctor.mapAdjunction l.adjunction).unit ≫
      l.iso.hom ▷ F.homotopyTwoFunctor.map g = adj.unit
    rw [StrictPseudofunctor.mapAdjunction_unit', l.map_unit]
    simp
  · change F.homotopyTwoFunctor.map g ◁ l.iso.inv ≫
      (F.homotopyTwoFunctor.mapAdjunction l.adjunction).counit = adj.counit
    rw [StrictPseudofunctor.mapAdjunction_counit', l.map_counit]
    simp

namespace IsBiequivalence

variable (hF : F.IsBiequivalence)

/-- Create a right adjoint to the given 1-cell from an adjunction for its image. -/
def createRightAdjoint (adj : Bicategory.Adjunction (F.homotopyTwoFunctor.map f) g') :
    F.RightAdjointLift adj := by
  let G := F.homotopyTwoFunctor.mapFunctor B A
  let : G.IsEquivalence := hF.toHomotopyTwoCategory.localEquivalence B A
  let r := G.objPreimage g'
  let e : F.homotopyTwoFunctor.map r ≅ g' := G.objObjPreimageIso g'
  let t := transportRightAdjoint adj e
  exact ⟨r, hF.reflectAdjunction t, e, hF.reflectAdjunction_unit t, hF.reflectAdjunction_counit t⟩

/-- Create a left adjoint to the given 1-cell from an adjunction for its image. -/
def createLeftAdjoint (adj : Bicategory.Adjunction f' (F.homotopyTwoFunctor.map g)) :
    F.LeftAdjointLift adj := by
  let G := F.homotopyTwoFunctor.mapFunctor A B
  let : G.IsEquivalence := hF.toHomotopyTwoCategory.localEquivalence A B
  let l := G.objPreimage f'
  let e : F.homotopyTwoFunctor.map l ≅ f' := G.objObjPreimageIso f'
  let t := transportLeftAdjoint adj e
  exact ⟨l, hF.reflectAdjunction t, e, hF.reflectAdjunction_unit t, hF.reflectAdjunction_counit t⟩

end IsBiequivalence

end CosmologicalFunctor

namespace CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

-- Take the projection of the walking isomorphism to the point. Create each
-- adjoint separately from the image adjunction. The newly created right
-- adjoint still gives a unit with distinct endpoints.
open SSet Limits in
example :
    let X : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let Y : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let f : X ⟶ Y := ObjectProperty.homMk (terminal.from coherentIso)
    let N := coherentNerveCosmologicalFunctor.{0}.homotopyTwoFunctor
    let hN := coherentNerveCosmologicalFunctor_isBiequivalence.{0}
    ∃ g : Y ⟶ X, ∃ t : Bicategory.Adjunction (N.map (ofHom f)) (N.map (ofHom g)),
      let r := hN.createRightAdjoint t
      let l := hN.createLeftAdjoint t
      ofHom f ≫ r.right ≠ 𝟙 (of X) ∧
      transportRightAdjoint (N.mapAdjunction r.adjunction) r.iso.symm = t ∧
      transportLeftAdjoint (N.mapAdjunction l.adjunction) l.iso.symm = t := by
  intro X Y f N hN
  have hf : IsRepresentableEquivalence f :=
    (QCat.categoricalEquivalences_iff_representable f).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hf
  let t := N.mapAdjunction e.adj
  let r := hN.createRightAdjoint t
  let l := hN.createLeftAdjoint t
  refine ⟨e.inv, t, ?_, r.recover, l.recover⟩
  intro h
  let : IsSplitMono f := IsSplitMono.mk' ⟨r.right, h⟩
  let p := (ObjectProperty.ι Quasicategory).map f
  have he : SSet.yonedaEquiv.symm coherentIso.x₀.{0} = SSet.yonedaEquiv.symm coherentIso.x₁ :=
    (cancel_mono p).1 (terminal.hom_ext _ _)
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) (SSet.yonedaEquiv.symm.injective he))

end CompleteSegalSpaces

end

end LeanFormalizations
