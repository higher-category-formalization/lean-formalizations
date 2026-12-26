/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanFormalizations.CategoryTheory.LeibnizBifunctors
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

open CategoryTheory CategoryTheory.Limits Opposite
open LeanFormalizations.CategoryTheory

noncomputable section

universe w z u₁ u₂ u₃ v₁ v₂ v₃

section Arbitrary

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  [HasPushouts C₃] [HasPullbacks C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) (G : C₁ᵒᵖ ⥤ C₂ ⥤ C₃)
  (L₁ R₁ : MorphismProperty C₁) (L₂ R₂ : MorphismProperty C₂)
  (L₃ R₃ : MorphismProperty C₃)

-- Literal independent conditions, with separate preservation and the
-- correct variance of each membership; no adjunction is supplied.
example : IsLeftLeibnizBifunctor.{u₁,u₂,u₃,v₁,v₂,v₃,w,z} F L₁ L₂ L₃ ↔
    (∀ X₁, PreservesColimitsOfSize.{w,z} (F.obj X₁)) ∧
    (∀ X₂, PreservesColimitsOfSize.{w,z} (F.flip.obj X₂)) ∧
    (∀ (i : Arrow C₁) (j : Arrow C₂), L₁ i.hom → L₂ j.hom →
      L₃ ((F.leibnizPushout.obj i).obj j).hom) := Iff.rfl

example : IsRightLeibnizBifunctor.{u₁,u₂,u₃,v₁,v₂,v₃,w,z} F R₁ R₂ R₃ ↔
    (∀ X₁, PreservesLimitsOfSize.{w,z} (F.obj X₁)) ∧
    (∀ X₂, PreservesLimitsOfSize.{w,z} (F.flip.obj X₂)) ∧
    (∀ (i : Arrow C₁) (j : Arrow C₂), R₁ i.hom → R₂ j.hom →
      R₃ (covariantLeibnizPullback F i.hom j.hom)) := Iff.rfl

example : IsMixedRightLeibnizBifunctor.{u₁,u₂,u₃,v₁,v₂,v₃,w,z} G L₁ R₂ R₃ ↔
    (∀ X₁, PreservesLimitsOfSize.{w,z} (G.obj (op X₁))) ∧
    (∀ X₂, PreservesLimitsOfSize.{w,z} (G.flip.obj X₂)) ∧
    (∀ (i : Arrow C₁) (j : Arrow C₂), L₁ i.hom → R₂ j.hom →
      R₃ ((G.leibnizPullback.obj (op i)).obj j).hom) := Iff.rfl

-- The covariant map really is the original limit comparison, not a
-- membership predicate on an arbitrary map into a pullback.
example {X₁ Y₁ : C₁} (i : X₁ ⟶ Y₁) {X₂ Y₂ : C₂} (j : X₂ ⟶ Y₂)
    (k : (F.obj X₁).obj X₂ ⟶
      pullback ((F.obj Y₁).map j) ((F.map i).app Y₂))
    (hf : k ≫ pullback.fst ((F.obj Y₁).map j) ((F.map i).app Y₂) =
      (F.map i).app X₂)
    (hs : k ≫ pullback.snd ((F.obj Y₁).map j) ((F.map i).app Y₂) =
      (F.obj X₁).map j) :
    k = covariantLeibnizPullback F i j := by
  apply pullback.hom_ext
  · exact hf.trans (covariantLeibnizPullback_fst F i j).symm
  · exact hs.trans (covariantLeibnizPullback_snd F i j).symm

end Arbitrary

section TypeExample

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

private def swapBool : Bool ⟶ Bool := ↾fun b ↦ !b

private def collapseBool : Bool ⟶ PUnit := ↾fun _ ↦ PUnit.unit

-- Both actual pushout legs of a nonidentity left comparison.
example :
    let s := Functor.PushoutObjObj.ofHasPushout typeTensor swapBool collapseBool
    (s.inl ≫ s.ι) (false, true) = (false, PUnit.unit) := by
  dsimp only
  rewrite [Functor.PushoutObjObj.inl_ι]
  rfl

example :
    let s := Functor.PushoutObjObj.ofHasPushout typeTensor swapBool collapseBool
    (s.inr ≫ s.ι) (false, PUnit.unit) = (true, PUnit.unit) := by
  dsimp only
  rewrite [Functor.PushoutObjObj.inr_ι]
  rfl

-- The covariant pullback has the same nonidentity input square but
-- reverses the direction of the original induced comparison.
example :
    (covariantLeibnizPullback typeTensor swapBool collapseBool ≫
      pullback.fst ((typeTensor.obj Bool).map collapseBool)
        ((typeTensor.map swapBool).app PUnit)) (false, true) = (true, true) := by
  rewrite [covariantLeibnizPullback_fst]
  rfl

example :
    (covariantLeibnizPullback typeTensor swapBool collapseBool ≫
      pullback.snd ((typeTensor.obj Bool).map collapseBool)
        ((typeTensor.map swapBool).app PUnit)) (false, true) =
      (false, PUnit.unit) := by
  rewrite [covariantLeibnizPullback_snd]
  rfl

-- The first mixed map has direction PUnit → Bool in the functor's
-- opposite source; its action is precomposition by Bool → PUnit.
-- The second map really postcomposes by the moving permutation.
example :
    let s := Functor.PullbackObjObj.ofHasPullback typeHom collapseBool swapBool
    (s.π ≫ s.fst) (fun _ : PUnit ↦ false) true = false := by
  dsimp only
  rewrite [Functor.PullbackObjObj.π_fst]
  rfl

example :
    let s := Functor.PullbackObjObj.ofHasPullback typeHom collapseBool swapBool
    (s.π ≫ s.snd) (fun _ : PUnit ↦ false) PUnit.unit = true := by
  dsimp only
  rewrite [Functor.PullbackObjObj.π_snd]
  rfl

-- An actual WFS with every map in the right class. A left lift
-- against its own arrow produces the two-sided inverse.
private theorem typeIsoTopWFS :
    (MorphismProperty.isomorphisms Type).IsWeakFactorizationSystem
      (⊤ : MorphismProperty Type) where
  rlp := by
    apply MorphismProperty.ext
    intro X Y f
    constructor
    · intro _
      trivial
    · intro _ A B i hi
      let : IsIso i := hi
      infer_instance
  llp := by
    apply MorphismProperty.ext
    intro X Y f
    constructor
    · intro hf
      let sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
      let l := ((hf f trivial).sq_hasLift sq).exists_lift.some
      exact ⟨⟨l.l, l.fac_left, l.fac_right⟩⟩
    · intro hf
      let : IsIso f := hf
      exact (⊤ : MorphismProperty Type).llp_of_isIso f
  hasFactorization := ⟨fun f ↦ ⟨{
    Z := _
    i := 𝟙 _
    p := f
    fac := by simp
    hi := inferInstance
    hp := trivial }⟩⟩

-- Even for this WFS on each of the three complete categories,
-- membership in the right class is automatic but cannot imply the
-- right Leibniz condition. Bool × PUnit is not terminal.
example :
    (MorphismProperty.isomorphisms Type).IsWeakFactorizationSystem
      (⊤ : MorphismProperty Type) ∧
    (∀ (i j : Arrow Type),
      (⊤ : MorphismProperty Type) (covariantLeibnizPullback typeTensor i.hom j.hom)) ∧
    ¬ IsRightLeibnizBifunctor.{1,1,1,0,0,0,0,0} typeTensor
      (⊤ : MorphismProperty Type) ⊤ ⊤ := by
  refine ⟨typeIsoTopWFS, fun _ _ ↦ trivial, ?_⟩
  intro h
  let : PreservesLimitsOfSize.{0,0} (typeTensor.obj Bool) := h.1 Bool
  have ht : IsTerminal (Bool × PUnit : Type) :=
    IsTerminal.isTerminalObj (typeTensor.obj Bool) (PUnit : Type) Types.isTerminalPUnit
  let f : PUnit ⟶ Bool × PUnit := ↾fun _ ↦ (false, PUnit.unit)
  let g : PUnit ⟶ Bool × PUnit := ↾fun _ ↦ (true, PUnit.unit)
  have he := ht.hom_ext f g
  exact (by decide : false ≠ true)
    (congrArg (fun m : PUnit ⟶ Bool × PUnit ↦ (m PUnit.unit).1) he)

end TypeExample

end
