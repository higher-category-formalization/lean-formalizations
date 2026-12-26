/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanFormalizations.CategoryTheory.LeibnizTwoVariableAdjunction
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

open CategoryTheory CategoryTheory.Limits Opposite
open LeanFormalizations.CategoryTheory

noncomputable section

universe w z u₁ u₂ u₃ v₁ v₂ v₃

section Arbitrary

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
  {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
  (adjG : F ⊣₂ G) (adjH : F.flip ⊣₂ H)

-- In particular the two contravariant slots preserve limits; these are
-- not the ordinary right adjoint instances in the result variable.
example (X₃ : C₃) : PreservesLimitsOfSize.{w,z} (G.flip.obj X₃) :=
  (twoVariableAdjunction_separatePreservation adjG adjH).2.2.2.1 X₃

example (X₃ : C₃) : PreservesLimitsOfSize.{w,z} (H.flip.obj X₃) :=
  (twoVariableAdjunction_separatePreservation adjG adjH).2.2.2.2.2 X₃

variable [HasPushouts C₃] [HasPullbacks C₁] [HasPullbacks C₂]
  (L₁ R₁ : MorphismProperty C₁) (L₂ R₂ : MorphismProperty C₂)
  (L₃ R₃ : MorphismProperty C₃)
  [L₁.IsWeakFactorizationSystem R₁] [L₂.IsWeakFactorizationSystem R₂]
  [L₃.IsWeakFactorizationSystem R₃]

example :
    let T : Prop :=
      (∀ X₁, PreservesColimitsOfSize.{w,z} (F.obj X₁)) ∧
      (∀ X₂, PreservesColimitsOfSize.{w,z} (F.flip.obj X₂)) ∧
      (∀ (i : Arrow C₁) (j : Arrow C₂), L₁ i.hom → L₂ j.hom →
        L₃ ((F.leibnizPushout.obj i).obj j).hom)
    let C : Prop :=
      (∀ X₁, PreservesLimitsOfSize.{w,z} (G.obj (op X₁))) ∧
      (∀ X₃, PreservesLimitsOfSize.{w,z} (G.flip.obj X₃)) ∧
      (∀ (i : Arrow C₁) (k : Arrow C₃), L₁ i.hom → R₃ k.hom →
        R₂ ((G.leibnizPullback.obj (op i)).obj k).hom)
    let M : Prop :=
      (∀ X₂, PreservesLimitsOfSize.{w,z} (H.obj (op X₂))) ∧
      (∀ X₃, PreservesLimitsOfSize.{w,z} (H.flip.obj X₃)) ∧
      (∀ (j : Arrow C₂) (k : Arrow C₃), L₂ j.hom → R₃ k.hom →
        R₁ ((H.leibnizPullback.obj (op j)).obj k).hom)
    (T ↔ C) ∧ (T ↔ M) :=
  leibnizTwoVariableAdjunction_iff adjG adjH L₁ R₁ L₂ R₂ L₃ R₃

end Arbitrary

section TypeExample

-- The literal cartesian product of sets and the ordinary function-set
-- bifunctor. Both adjunctions use the specified product with the
-- original argument order; the second unit inserts its value first.
private abbrev typeTensor : Type ⥤ Type ⥤ Type where
  obj A := {
    obj := fun B ↦ A × B
    map := fun f ↦ ↾fun x ↦ (x.1, f x.2)
    map_id := by intro B; rfl
    map_comp := by intro B B' B'' f g; rfl }
  map f := {
    app := fun _ ↦ ↾fun x ↦ (f x.1, x.2)
    naturality := by intro B B' g; rfl }
  map_id := by intro A; rfl
  map_comp := by intro A A' A'' f g; rfl

private abbrev typeHom : Typeᵒᵖ ⥤ Type ⥤ Type where
  obj A := {
    obj := fun B ↦ A.unop → B
    map := fun f ↦ ↾fun g x ↦ f (g x)
    map_id := by intro B; rfl
    map_comp := by intro B B' B'' f g; rfl }
  map f := {
    app := fun _ ↦ ↾fun g x ↦ g (f.unop x)
    naturality := by intro B B' g; rfl }
  map_id := by intro A; rfl
  map_comp := by intro A A' A'' f g; rfl

private abbrev typeAdjG : typeTensor ⊣₂ typeHom where
  adj A := {
    unit := {
      app := fun B ↦ ↾fun (b : B) (a : A) ↦ (a, b)
      naturality := by intro B B' f; rfl }
    counit := {
      app := fun B ↦ ↾fun (p : A × (A → B)) ↦ p.2 p.1
      naturality := by intro B B' f; rfl }
    left_triangle_components := by intro B; rfl
    right_triangle_components := by intro B; rfl }
  unit_whiskerRight_map := by intro A A' f; rfl

private abbrev typeAdjH : typeTensor.flip ⊣₂ typeHom where
  adj A := {
    unit := {
      app := fun B ↦ ↾fun (b : B) (a : A) ↦ (b, a)
      naturality := by intro B B' f; rfl }
    counit := {
      app := fun B ↦ ↾fun (p : (A → B) × A) ↦ p.1 p.2
      naturality := by intro B B' f; rfl }
    left_triangle_components := by intro B; rfl
    right_triangle_components := by intro B; rfl }
  unit_whiskerRight_map := by intro A A' f; rfl

-- The two-variable action and both units move specified nonconstant
-- points rather than specializing to a trivial category or an identity
-- functor.
private def swapBool : Bool ⟶ Bool := ↾fun b ↦ !b
private def collapseBool : Bool ⟶ PUnit := ↾fun _ ↦ PUnit.unit

example : (typeTensor.map swapBool).app Bool (false, true) = (true, true) := rfl

example : (typeTensor.flip.map collapseBool).app Bool (true, false) =
    (true, PUnit.unit) := rfl

example : (typeHom.map swapBool.op).app Bool id false = true := rfl

example : (typeAdjG.adj Bool).unit.app Bool false true = (true, false) := rfl

example : (typeAdjH.adj Bool).unit.app Bool false true = (false, true) := rfl

-- An actual weak factorization system: every map on the left, exactly
-- isomorphisms on the right. The self-square forces a two-sided inverse.
private theorem typeTopIsoWFS :
    (⊤ : MorphismProperty Type).IsWeakFactorizationSystem (MorphismProperty.isomorphisms Type) where
  rlp := by
    apply MorphismProperty.ext
    intro X Y f
    constructor
    · intro hf
      let sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
      let l := ((hf f trivial).sq_hasLift sq).exists_lift.some
      exact ⟨⟨l.l, l.fac_left, l.fac_right⟩⟩
    · intro hf
      let : IsIso f := hf
      exact (⊤ : MorphismProperty Type).rlp_of_isIso f
  llp := by
    apply MorphismProperty.ext
    intro X Y f
    constructor
    · intro _
      trivial
    · intro _ A B p hp
      let : IsIso p := hp
      infer_instance
  hasFactorization := ⟨fun f ↦ ⟨{
    Z := _
    i := f
    p := 𝟙 _
    fac := by simp
    hi := trivial
    hp := inferInstance }⟩⟩

private theorem swapBoolIso : IsIso swapBool :=
  ⟨⟨swapBool, by ext b; cases b <;> rfl,
    by ext b; cases b <;> rfl⟩⟩

example : ¬ IsIso collapseBool := by
  intro h
  have hi := (CategoryTheory.isIso_iff_bijective collapseBool).mp h
  exact (by decide : false ≠ true) (hi.1 (show collapseBool false = collapseBool true by rfl))

-- The class inclusion for the actual Leibniz pushout in this WFS is
-- automatic. The two other inclusions, including their limit clauses,
-- follow from the full equivalence, not a separate arbitrary-class
-- lifting predicate theorem.
private theorem typeCotensorAndHom :
    (∀ X, PreservesLimitsOfSize.{0,0} (typeHom.obj (op X))) ∧
    (∀ Z, PreservesLimitsOfSize.{0,0} (typeHom.flip.obj Z)) ∧
    (∀ (i : Arrow Type) (k : Arrow Type), IsIso k.hom →
      IsIso ((typeHom.leibnizPullback.obj (op i)).obj k).hom) := by
  let : (⊤ : MorphismProperty Type).IsWeakFactorizationSystem (MorphismProperty.isomorphisms Type) :=
    typeTopIsoWFS
  have ht :
      (∀ X, PreservesColimitsOfSize.{0,0} (typeTensor.obj X)) ∧
      (∀ Y, PreservesColimitsOfSize.{0,0} (typeTensor.flip.obj Y)) ∧
      (∀ (i j : Arrow Type),
        (⊤ : MorphismProperty Type) i.hom → (⊤ : MorphismProperty Type) j.hom →
        (⊤ : MorphismProperty Type) ((typeTensor.leibnizPushout.obj i).obj j).hom) :=
    ⟨(twoVariableAdjunction_separatePreservation typeAdjG typeAdjH).1,
      (twoVariableAdjunction_separatePreservation typeAdjG typeAdjH).2.1,
      fun _ _ _ _ ↦ trivial⟩
  have hc := (leibnizTwoVariableAdjunction_iff typeAdjG typeAdjH
    ⊤ (MorphismProperty.isomorphisms Type)
    ⊤ (MorphismProperty.isomorphisms Type)
    ⊤ (MorphismProperty.isomorphisms Type)).1.mp ht
  exact ⟨hc.1, hc.2.1, fun i k hk ↦ hc.2.2 i k trivial hk⟩

-- Repeat for the exchanged adjunction, keeping the identical chosen
-- Leibniz pushout condition, and read back each specific pullback arrow.
private theorem typeHomLeibniz :
    ∀ (j : Arrow Type) (k : Arrow Type), IsIso k.hom →
      IsIso ((typeHom.leibnizPullback.obj (op j)).obj k).hom := by
  let : (⊤ : MorphismProperty Type).IsWeakFactorizationSystem (MorphismProperty.isomorphisms Type) :=
    typeTopIsoWFS
  have ht :
      (∀ X, PreservesColimitsOfSize.{0,0} (typeTensor.obj X)) ∧
      (∀ Y, PreservesColimitsOfSize.{0,0} (typeTensor.flip.obj Y)) ∧
      (∀ (i j : Arrow Type),
        (⊤ : MorphismProperty Type) i.hom → (⊤ : MorphismProperty Type) j.hom →
        (⊤ : MorphismProperty Type) ((typeTensor.leibnizPushout.obj i).obj j).hom) :=
    ⟨(twoVariableAdjunction_separatePreservation typeAdjG typeAdjH).1,
      (twoVariableAdjunction_separatePreservation typeAdjG typeAdjH).2.1,
      fun _ _ _ _ ↦ trivial⟩
  have hh := (leibnizTwoVariableAdjunction_iff typeAdjG typeAdjH
    ⊤ (MorphismProperty.isomorphisms Type)
    ⊤ (MorphismProperty.isomorphisms Type)
    ⊤ (MorphismProperty.isomorphisms Type)).2.mp ht
  exact fun j k hk ↦ hh.2.2 j k trivial hk

example :
    IsIso ((typeHom.leibnizPullback.obj (op (Arrow.mk collapseBool))).obj
      (Arrow.mk swapBool)).hom :=
  typeCotensorAndHom.2.2 _ _ swapBoolIso

example :
    IsIso ((typeHom.leibnizPullback.obj (op (Arrow.mk collapseBool))).obj
      (Arrow.mk swapBool)).hom :=
  typeHomLeibniz _ _ swapBoolIso

end TypeExample

end
