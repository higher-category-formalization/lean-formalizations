/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Adjunction.ParametrizedLimits
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Leibniz conditions for a two-variable adjunction

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma C.2.11.
The six separate continuity conditions follow from the two actual
parametrized adjunctions. The three class conditions are then equivalent
by the specified Leibniz lifting transpositions and the weak factorization
system characterizations. In the second transpose the flipped pushout
retains the very same induced arrow, not an independently chosen pushout.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w z u₁ u₂ u₃ v₁ v₂ v₃

namespace LeanFormalizations.CategoryTheory

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
  {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
  {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁}

/-- A two-variable adjunction supplies all six separate continuity
conditions, for diagrams of arbitrary size. In the contravariant
variables the diagrams are diagrams in the opposite categories. -/
theorem twoVariableAdjunction_separatePreservation
    (adjG : F ⊣₂ G) (adjH : F.flip ⊣₂ H) :
    (∀ X₁, PreservesColimitsOfSize.{w,z} (F.obj X₁)) ∧
    (∀ X₂, PreservesColimitsOfSize.{w,z} (F.flip.obj X₂)) ∧
    (∀ X₁, PreservesLimitsOfSize.{w,z} (G.obj (op X₁))) ∧
    (∀ X₃, PreservesLimitsOfSize.{w,z} (G.flip.obj X₃)) ∧
    (∀ X₂, PreservesLimitsOfSize.{w,z} (H.obj (op X₂))) ∧
    (∀ X₃, PreservesLimitsOfSize.{w,z} (H.flip.obj X₃)) := by
  refine ⟨fun X₁ ↦ (adjG.adj X₁).leftAdjoint_preservesColimits,
    fun X₂ ↦ (adjH.adj X₂).leftAdjoint_preservesColimits,
    fun X₁ ↦ (adjG.adj X₁).rightAdjoint_preservesLimits,
    ?_, fun X₂ ↦ (adjH.adj X₂).rightAdjoint_preservesLimits, ?_⟩
  · intro X₃
    constructor
    intro J _
    let : ∀ X₂ : C₂, PreservesColimitsOfShape Jᵒᵖ (F.flip.obj X₂) :=
      fun X₂ ↦
        ((adjH.adj X₂).leftAdjoint_preservesColimits :
          PreservesColimitsOfSize.{w,z} (F.flip.obj X₂)).preservesColimitsOfShape
    exact adjG.preservesLimitsOfShape_flip_obj J X₃
  · intro X₃
    constructor
    intro J _
    let : ∀ X₁ : C₁, PreservesColimitsOfShape Jᵒᵖ (F.flip.flip.obj X₁) :=
      fun X₁ ↦
        ((adjG.adj X₁).leftAdjoint_preservesColimits :
          PreservesColimitsOfSize.{w,z} (F.obj X₁)).preservesColimitsOfShape
    exact adjH.preservesLimitsOfShape_flip_obj J X₃

/-- The tensor, cotensor, and hom of a two-variable adjunction satisfy
equivalent Leibniz (co)continuity conditions for three specified weak
factorization systems. Each condition includes its own separate
(co)continuity and the original class membership of the actual arrow.
Only the pushouts and pullbacks used by the Leibniz constructions
are needed in addition to the supplied adjunctions. -/
theorem leibnizTwoVariableAdjunction_iff
    (adjG : F ⊣₂ G) (adjH : F.flip ⊣₂ H)
    [HasPushouts C₃] [HasPullbacks C₁] [HasPullbacks C₂]
    (L₁ R₁ : MorphismProperty C₁) (L₂ R₂ : MorphismProperty C₂)
    (L₃ R₃ : MorphismProperty C₃)
    [L₁.IsWeakFactorizationSystem R₁] [L₂.IsWeakFactorizationSystem R₂]
    [L₃.IsWeakFactorizationSystem R₃] :
    let tensorLeibniz : Prop :=
      (∀ X₁, PreservesColimitsOfSize.{w,z} (F.obj X₁)) ∧
      (∀ X₂, PreservesColimitsOfSize.{w,z} (F.flip.obj X₂)) ∧
      (∀ (i : Arrow C₁) (j : Arrow C₂), L₁ i.hom → L₂ j.hom →
        L₃ ((F.leibnizPushout.obj i).obj j).hom)
    let cotensorLeibniz : Prop :=
      (∀ X₁, PreservesLimitsOfSize.{w,z} (G.obj (op X₁))) ∧
      (∀ X₃, PreservesLimitsOfSize.{w,z} (G.flip.obj X₃)) ∧
      (∀ (i : Arrow C₁) (k : Arrow C₃), L₁ i.hom → R₃ k.hom →
        R₂ ((G.leibnizPullback.obj (op i)).obj k).hom)
    let homLeibniz : Prop :=
      (∀ X₂, PreservesLimitsOfSize.{w,z} (H.obj (op X₂))) ∧
      (∀ X₃, PreservesLimitsOfSize.{w,z} (H.flip.obj X₃)) ∧
      (∀ (j : Arrow C₂) (k : Arrow C₃), L₂ j.hom → R₃ k.hom →
        R₁ ((H.leibnizPullback.obj (op j)).obj k).hom)
    (tensorLeibniz ↔ cotensorLeibniz) ∧ (tensorLeibniz ↔ homLeibniz) := by
  dsimp only
  obtain ⟨hF₁, hF₂, hG₁, hG₂, hH₁, hH₂⟩ :=
    (twoVariableAdjunction_separatePreservation adjG adjH :
      (∀ X₁, PreservesColimitsOfSize.{w,z} (F.obj X₁)) ∧
      (∀ X₂, PreservesColimitsOfSize.{w,z} (F.flip.obj X₂)) ∧
      (∀ X₁, PreservesLimitsOfSize.{w,z} (G.obj (op X₁))) ∧
      (∀ X₃, PreservesLimitsOfSize.{w,z} (G.flip.obj X₃)) ∧
      (∀ X₂, PreservesLimitsOfSize.{w,z} (H.obj (op X₂))) ∧
      (∀ X₃, PreservesLimitsOfSize.{w,z} (H.flip.obj X₃)))
  constructor
  · constructor
    · rintro ⟨_, _, ht⟩
      refine ⟨hG₁, hG₂, ?_⟩
      intro i k hi hk
      rw [← MorphismProperty.rlp_eq_of_wfs L₂ R₂]
      intro X₂ Y₂ j hj
      exact (adjG.hasLiftingProperty_iff
        (Functor.PushoutObjObj.ofHasPushout F i.hom j)
        (Functor.PullbackObjObj.ofHasPullback G i.hom k.hom)).mp
          (MorphismProperty.hasLiftingProperty_of_wfs
            (W₁ := L₃) (W₂ := R₃) _ k.hom (ht i (Arrow.mk j) hi hj) hk)
    · rintro ⟨_, _, hc⟩
      refine ⟨hF₁, hF₂, ?_⟩
      intro i j hi hj
      rw [← MorphismProperty.llp_eq_of_wfs L₃ R₃]
      intro X₃ Y₃ k hk
      exact (adjG.hasLiftingProperty_iff
        (Functor.PushoutObjObj.ofHasPushout F i.hom j.hom)
        (Functor.PullbackObjObj.ofHasPullback G i.hom k)).mpr
          (MorphismProperty.hasLiftingProperty_of_wfs
            (W₁ := L₂) (W₂ := R₂) j.hom _ hj (hc i (Arrow.mk k) hi hk))
  · constructor
    · rintro ⟨_, _, ht⟩
      refine ⟨hH₁, hH₂, ?_⟩
      intro j k hj hk
      rw [← MorphismProperty.rlp_eq_of_wfs L₁ R₁]
      intro X₁ Y₁ i hi
      exact (adjH.hasLiftingProperty_iff
        (Functor.PushoutObjObj.ofHasPushout F i j.hom).flip
        (Functor.PullbackObjObj.ofHasPullback H j.hom k.hom)).mp
          (MorphismProperty.hasLiftingProperty_of_wfs
            (W₁ := L₃) (W₂ := R₃) _ k.hom (ht (Arrow.mk i) j hi hj) hk)
    · rintro ⟨_, _, hh⟩
      refine ⟨hF₁, hF₂, ?_⟩
      intro i j hi hj
      rw [← MorphismProperty.llp_eq_of_wfs L₃ R₃]
      intro X₃ Y₃ k hk
      exact (adjH.hasLiftingProperty_iff
        (Functor.PushoutObjObj.ofHasPushout F i.hom j.hom).flip
        (Functor.PullbackObjObj.ofHasPullback H j.hom k)).mpr
          (MorphismProperty.hasLiftingProperty_of_wfs
            (W₁ := L₁) (W₂ := R₁) i.hom _ hi (hh j (Arrow.mk k) hj hk))

end LeanFormalizations.CategoryTheory

end

end
