module

public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Three lifting classes for a two-variable Leibniz adjunction

Riehl–Verity, *Elements of ∞-Category Theory*, Exercise C.2.v.
For the given adjunction in each variable, transpose the same prescribed
Leibniz pushout against a map to each of the two prescribed pullbacks.
The pushout flip retains its induced arrow. Quantification over any
three morphism properties then gives both exact class equivalences.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace LeanFormalizations.CategoryTheory

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]

/-- The same supplied Leibniz pushout arrow participates in both lifting transposes. -/
theorem leibnizLiftingProperty_pair
    {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}
    (adjG : F ⊣₂ G) (adjH : F.flip ⊣₂ H)
    {X₁ Y₁ : C₁} (f₁ : X₁ ⟶ Y₁)
    {X₂ Y₂ : C₂} (f₂ : X₂ ⟶ Y₂)
    {X₃ Y₃ : C₃} (f₃ : X₃ ⟶ Y₃)
    (sq12 : F.PushoutObjObj f₁ f₂)
    (sq13 : G.PullbackObjObj f₁ f₃)
    (sq23 : H.PullbackObjObj f₂ f₃) :
    (HasLiftingProperty sq12.ι f₃ ↔ HasLiftingProperty f₂ sq13.π) ∧
      (HasLiftingProperty sq12.ι f₃ ↔ HasLiftingProperty f₁ sq23.π) :=
  ⟨adjG.hasLiftingProperty_iff sq12 sq13,
    adjH.hasLiftingProperty_iff sq12.flip sq23⟩

/-- Both right-hand conditions are individually equivalent to the left
condition, on the actual arrow-category Leibniz bifunctors. -/
theorem leibnizLiftingClasses_iff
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
    (tensorLifts ↔ cotensorLifts) ∧ (tensorLifts ↔ homLifts) := by
  dsimp only
  constructor
  · constructor
    · intro ht i j k hi hj hk
      exact (leibnizLiftingProperty_pair adjG adjH i.hom j.hom k.hom
        (Functor.PushoutObjObj.ofHasPushout F i.hom j.hom)
        (Functor.PullbackObjObj.ofHasPullback G i.hom k.hom)
        (Functor.PullbackObjObj.ofHasPullback H j.hom k.hom)).1.mp
          (ht i j k hi hj hk)
    · intro hc i j k hi hj hk
      exact (leibnizLiftingProperty_pair adjG adjH i.hom j.hom k.hom
        (Functor.PushoutObjObj.ofHasPushout F i.hom j.hom)
        (Functor.PullbackObjObj.ofHasPullback G i.hom k.hom)
        (Functor.PullbackObjObj.ofHasPullback H j.hom k.hom)).1.mpr
          (hc i j k hi hj hk)
  · constructor
    · intro ht i j k hi hj hk
      exact (leibnizLiftingProperty_pair adjG adjH i.hom j.hom k.hom
        (Functor.PushoutObjObj.ofHasPushout F i.hom j.hom)
        (Functor.PullbackObjObj.ofHasPullback G i.hom k.hom)
        (Functor.PullbackObjObj.ofHasPullback H j.hom k.hom)).2.mp
          (ht i j k hi hj hk)
    · intro hh i j k hi hj hk
      exact (leibnizLiftingProperty_pair adjG adjH i.hom j.hom k.hom
        (Functor.PushoutObjObj.ofHasPushout F i.hom j.hom)
        (Functor.PullbackObjObj.ofHasPullback G i.hom k.hom)
        (Functor.PullbackObjObj.ofHasPullback H j.hom k.hom)).2.mpr
          (hh i j k hi hj hk)

end LeanFormalizations.CategoryTheory

end

end
