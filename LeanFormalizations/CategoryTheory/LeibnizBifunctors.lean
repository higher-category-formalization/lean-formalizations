/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Leibniz bifunctor conditions

Riehl–Verity, *Elements of ∞-Category Theory*, Definition C.2.10.
The left, covariant right, and mixed-variance right conditions are
independent of any adjunction. The morphism properties are parameters:
taking them to be the indicated halves of three weak factorization
systems, on the original complete or cocomplete categories, gives the
source definition. The predicates need only the actual pushouts or
pullbacks to be defined and express preservation in the indicated
arbitrary diagram universes; they do not assert existence of all
(co)limits. The covariant pullback is the existing contravariant
construction with the first source replaced by its opposite.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace LeanFormalizations.CategoryTheory

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]

/-- The actual pullback comparison for a bifunctor covariant in both
variables. The existing mixed-variance construction is applied to the
opposite of the first map, using double-opposite elimination. -/
def covariantLeibnizPullback (F : C₁ ⥤ C₂ ⥤ C₃)
    [HasPullbacks C₃] {X₁ Y₁ : C₁} (i : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (j : X₂ ⟶ Y₂) :
    (F.obj X₁).obj X₂ ⟶
      pullback ((F.obj Y₁).map j) ((F.map i).app Y₂) :=
  (Functor.PullbackObjObj.ofHasPullback (unopUnop C₁ ⋙ F) i.op j).π

/-- The first specified projection of the covariant comparison. -/
theorem covariantLeibnizPullback_fst (F : C₁ ⥤ C₂ ⥤ C₃)
    [HasPullbacks C₃] {X₁ Y₁ : C₁} (i : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (j : X₂ ⟶ Y₂) :
    covariantLeibnizPullback F i j ≫
      pullback.fst ((F.obj Y₁).map j) ((F.map i).app Y₂) =
      (F.map i).app X₂ :=
  (Functor.PullbackObjObj.ofHasPullback (unopUnop C₁ ⋙ F) i.op j).π_fst

/-- The second specified projection of the covariant comparison. -/
theorem covariantLeibnizPullback_snd (F : C₁ ⥤ C₂ ⥤ C₃)
    [HasPullbacks C₃] {X₁ Y₁ : C₁} (i : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (j : X₂ ⟶ Y₂) :
    covariantLeibnizPullback F i j ≫
      pullback.snd ((F.obj Y₁).map j) ((F.map i).app Y₂) =
      (F.obj X₁).map j :=
  (Functor.PullbackObjObj.ofHasPullback (unopUnop C₁ ⋙ F) i.op j).π_snd

/-- A left Leibniz bifunctor separately preserves colimits and sends
pairs of specified left maps to left maps by the actual pushout product. -/
def IsLeftLeibnizBifunctor.{w,z} (F : C₁ ⥤ C₂ ⥤ C₃)
    [HasPushouts C₃] (L₁ : MorphismProperty C₁)
    (L₂ : MorphismProperty C₂) (L₃ : MorphismProperty C₃) : Prop :=
  (∀ X₁, PreservesColimitsOfSize.{w,z} (F.obj X₁)) ∧
  (∀ X₂, PreservesColimitsOfSize.{w,z} (F.flip.obj X₂)) ∧
  (∀ (i : Arrow C₁) (j : Arrow C₂), L₁ i.hom → L₂ j.hom →
    L₃ ((F.leibnizPushout.obj i).obj j).hom)

/-- A covariant right Leibniz bifunctor separately preserves limits and
sends two specified right maps to a right map by the actual pullback
comparison. -/
def IsRightLeibnizBifunctor.{w,z} (F : C₁ ⥤ C₂ ⥤ C₃)
    [HasPullbacks C₃] (R₁ : MorphismProperty C₁)
    (R₂ : MorphismProperty C₂) (R₃ : MorphismProperty C₃) : Prop :=
  (∀ X₁, PreservesLimitsOfSize.{w,z} (F.obj X₁)) ∧
  (∀ X₂, PreservesLimitsOfSize.{w,z} (F.flip.obj X₂)) ∧
  (∀ (i : Arrow C₁) (j : Arrow C₂), R₁ i.hom → R₂ j.hom →
    R₃ (covariantLeibnizPullback F i.hom j.hom))

/-- A right Leibniz bifunctor contravariant in its first variable sends
colimits there to limits, preserves limits in its second variable, and
sends a left map and a right map to a right map. -/
def IsMixedRightLeibnizBifunctor.{w,z} (G : C₁ᵒᵖ ⥤ C₂ ⥤ C₃)
    [HasPullbacks C₃] (L₁ : MorphismProperty C₁)
    (R₂ : MorphismProperty C₂) (R₃ : MorphismProperty C₃) : Prop :=
  (∀ X₁, PreservesLimitsOfSize.{w,z} (G.obj (op X₁))) ∧
  (∀ X₂, PreservesLimitsOfSize.{w,z} (G.flip.obj X₂)) ∧
  (∀ (i : Arrow C₁) (j : Arrow C₂), L₁ i.hom → R₂ j.hom →
    R₃ ((G.leibnizPullback.obj (op i)).obj j).hom)

end LeanFormalizations.CategoryTheory

end

end
