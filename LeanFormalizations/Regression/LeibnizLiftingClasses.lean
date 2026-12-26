module

import LeanFormalizations.CategoryTheory.LeibnizLiftingClasses

/-! Ordinary-import regression for both actual transposes and all three lifting classes. -/

open CategoryTheory CategoryTheory.Limits Opposite LeanFormalizations.CategoryTheory

noncomputable section

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]

-- The moving, user-supplied pushout is literally the same left arrow when
-- the variable is switched. Its two original legs are still available.
example {F : C₁ ⥤ C₂ ⥤ C₃}
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂)
    (sq : F.PushoutObjObj f₁ f₂) :
    sq.flip.ι = sq.ι ∧ sq.inl ≫ sq.ι = (F.obj Y₁).map f₂ ∧
      sq.inr ≫ sq.ι = (F.map f₁).app Y₂ :=
  ⟨rfl, sq.inl_ι, sq.inr_ι⟩

-- Actual square transposition and its lift, not only existence.
example {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    (adjG : F ⊣₂ G)
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂)
    {X₃ Y₃ : C₃} (f₃ : X₃ ⟶ Y₃)
    (sq12 : F.PushoutObjObj f₁ f₂) (sq13 : G.PullbackObjObj f₁ f₃)
    (α : Arrow.mk sq12.ι ⟶ Arrow.mk f₃) (l : Arrow.LiftStruct α) :
    ((adjG.arrowHomEquiv sq12 sq13) α).right ≫ sq13.fst =
        adjG.homEquiv (sq12.inr ≫ α.left) ∧
      (adjG.liftStructEquiv sq12 sq13 α l).l = adjG.homEquiv l.l :=
  ⟨adjG.arrowHomEquiv_apply_right_fst sq12 sq13 α, rfl⟩

-- A failure of one of the three supplied lifting tests propagates
-- through both equivalences. No left/right membership has been swapped.
example {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    (adjG : F ⊣₂ G) (adjH : F.flip ⊣₂ H)
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂)
    {X₃ Y₃ : C₃} (f₃ : X₃ ⟶ Y₃)
    (sq12 : F.PushoutObjObj f₁ f₂)
    (sq13 : G.PullbackObjObj f₁ f₃)
    (sq23 : H.PullbackObjObj f₂ f₃)
    (hn : ¬ HasLiftingProperty f₁ sq23.π) :
    ¬ HasLiftingProperty sq12.ι f₃ ∧ ¬ HasLiftingProperty f₂ sq13.π := by
  have e := leibnizLiftingProperty_pair adjG adjH f₁ f₂ f₃ sq12 sq13 sq23
  exact ⟨fun h => hn (e.2.mp h), fun h => hn (e.2.mp (e.1.mpr h))⟩

-- A separate ordinary client consumes the public whole-class theorem with
-- arbitrary moving morphism properties and both actual Leibniz pullbacks.
example
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    (adjG : F ⊣₂ G) (adjH : F.flip ⊣₂ H)
    [HasPushouts C₃] [HasPullbacks C₁] [HasPullbacks C₂]
    (A : MorphismProperty C₁) (B : MorphismProperty C₂) (C : MorphismProperty C₃) :
    let tensorLifts : Prop := ∀ (i : Arrow C₁) (j : Arrow C₂) (k : Arrow C₃),
      A i.hom → B j.hom → C k.hom →
      HasLiftingProperty ((F.leibnizPushout.obj i).obj j).hom k.hom
    let cotensorLifts : Prop := ∀ (i : Arrow C₁) (j : Arrow C₂) (k : Arrow C₃),
      A i.hom → B j.hom → C k.hom →
      HasLiftingProperty j.hom ((G.leibnizPullback.obj (op i)).obj k).hom
    let homLifts : Prop := ∀ (i : Arrow C₁) (j : Arrow C₂) (k : Arrow C₃),
      A i.hom → B j.hom → C k.hom →
      HasLiftingProperty i.hom ((H.leibnizPullback.obj (op j)).obj k).hom
    (tensorLifts ↔ cotensorLifts) ∧ (tensorLifts ↔ homLifts) :=
  leibnizLiftingClasses_iff adjG adjH A B C

end
