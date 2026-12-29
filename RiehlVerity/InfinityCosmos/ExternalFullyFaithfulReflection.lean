module

public import RiehlVerity.InfinityCosmos.InternalFullyFaithfulReflection
public import RiehlVerity.InfinityCosmos.AdjunctionPreservesLimits
public import RiehlVerity.InfinityCosmos.ReflectAbsoluteLifting
public import RiehlVerity.InfinityCosmos.FullyFaithfulLifting
public import LeanFormalizations.InfinityCosmos.SimplicialCotensorAction

/-!
# Reflection of limits and colimits for external diagrams

[Riehl–Verity, Elements, Proposition 2.4.7, pp. 61–62](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=75).
We use the conical universal properties and the Leibniz map out of the
empty weight to show that power by J is cosmological. The double
transpose calculation checks its actual comparison with power by W.

A cosmological functor carries the absolute right lift of a fully faithful
map through itself to the identity lift of the image, by the left unitor
law and Corollary 3.5.7. Thus full faithfulness holds for the power at
every probe. Apply the existing reflection squares to the specified
image cells from AdjunctionPreservesLimits. The internal case is in
InternalFullyFaithfulReflection.

Mathlib, Apache-2.0 (see LICENSES/Mathlib-Apache-2.0.txt):
[enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L76-L157)
by Joël Riou (copyright 2024),
[currying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L146-L204)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou
(copyright 2020 Kim Morrison),
[representable isomorphism test](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Yoneda.lean#L891-L899)
by Kim Morrison (copyright 2017), and
[strict pseudofunctors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/StrictPseudofunctor.lean#L35-L107)
by Calle Sönne (copyright 2025).
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory
open scoped Simplicial Bicategory

universe u v w k

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J : SSet.{v}) {A B X : C}

namespace SimplicialCotensor

local notation "G" => underlyingFunctor (enriched (K.cotensor J))

private def emptyTerminal (A : C) : IsTerminal (K.cotensor (⊥_ SSet.{v}) A).obj := by
  refine IsTerminal.ofUniqueHom
    (fun X ↦ ((K.cotensor _ A).homEquiv X).symm (initial.to _)) ?_
  intro X f
  apply ((K.cotensor _ A).homEquiv X).injective
  exact initialIsInitial.hom_ext _ _

/-- Power preserves isofibrations via the Leibniz map for the empty inclusion. -/
theorem mapIsofibration (f : A ⟶ B) (hf : K.isofibrations f) :
    K.isofibrations ((G).map f) := by
  rw [enriched_map]
  change K.isofibrations ((K.cotensor J A).postcompose (K.cotensor J B) f)
  let I := ⊥_ SSet.{v}
  let i : I ⟶ J := initial.to _
  have : Mono i := by unfold i; infer_instance
  let p := (K.cotensor I A).postcompose (K.cotensor I B) f
  let q := (K.cotensor J B).restrict (K.cotensor I B) i
  let : HasPullback p q := (K.leibnizPullback i f hf).toHasLimit
  have : IsIso p := isIso_of_isTerminal (emptyTerminal K A) (emptyTerminal K B) p
  have : IsIso (pullback.snd p q) := (IsPullback.of_hasPullback p q).isIso_snd_of_isIso
  simpa only [p, q, leibnizMap, pullback.lift_snd] using
    K.isofibration_comp (K.isofibration_leibnizMap i f hf)
      (K.isofibration_of_isIso (pullback.snd p q))

private theorem post (f : A ⟶ B) (p : X ⟶ (K.cotensor J A).obj) :
    (K.cotensor J B).homEquiv X (p ≫ (G).map f) =
      (K.cotensor J A).homEquiv X p ≫ eHomWhiskerLeft SSet.{v} X f := by
  rw [enriched_map, homEquiv_apply, eHomWhiskerRight_comp, eval_postcompose_assoc,
    eHom_whisker_exchange, homEquiv_apply, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private def cone {D : Type w} [Category.{k} D] {F : D ⥤ C}
    (s : Cone (F ⋙ (G))) : Cone (F ⋙ eCoyoneda SSet.{v} s.pt) where
  pt := J
  π :=
    { app := fun i ↦ (K.cotensor J (F.obj i)).homEquiv s.pt (s.π.app i)
      naturality := fun i j g ↦ by
        change 𝟙 _ ≫ _ = _ ≫ eHomWhiskerLeft SSet.{v} s.pt (F.map g)
        rw [Category.id_comp]
        exact (congrArg ((K.cotensor J (F.obj j)).homEquiv s.pt) (s.w g).symm).trans
          (post K J (F.map g) (s.π.app i)) }

set_option backward.isDefEq.respectTransparency false in
/-- Each fixed-weight power preserves all existing conical limits. -/
theorem preservesConicalLimit {D : Type w} [Category.{k} D] (F : D ⥤ C)
    [HasConicalLimit SSet.{v} F] : PreservesLimit F (G) where
  preserves {c} hc := by
    let h (X : C) := isLimitOfPreserves (eCoyoneda SSet.{v} X) hc
    refine ⟨{ lift := fun s ↦ ((K.cotensor J c.pt).homEquiv s.pt).symm
                ((h s.pt).lift (cone K J s))
              fac := ?_
              uniq := ?_ }⟩
    · intro s i
      apply ((K.cotensor J (F.obj i)).homEquiv s.pt).injective
      change (K.cotensor J _).homEquiv _ (_ ≫ (G).map (c.π.app i)) = _
      rw [post, Equiv.apply_symm_apply]
      exact (h s.pt).fac (cone K J s) i
    · intro s m hm
      apply ((K.cotensor J c.pt).homEquiv s.pt).injective
      rw [Equiv.apply_symm_apply]
      apply (h s.pt).uniq (cone K J s)
      intro i
      change _ ≫ eHomWhiskerLeft SSet.{v} s.pt (c.π.app i) = _
      exact (post K J (c.π.app i) m).symm.trans
        (congrArg ((K.cotensor J (F.obj i)).homEquiv s.pt) (hm i))

open MonoidalCategory MonoidalClosed

private def transpose {W : SSet.{v}} (T : SimplicialCotensor W A) (X : C) (P : SSet.{v}) :
    (P ⟶ sHom X T.obj) ≃ (W ⊗ P ⟶ sHom X A) :=
  ((Iso.refl P).homCongr (T.homIso X)).trans ((ihom.adjunction W).homEquiv _ _).symm

private theorem transpose_app {W P : SSet.{v}} (T : SimplicialCotensor W A)
    (f : P ⟶ sHom X T.obj) (n : SimplexCategoryᵒᵖ) (w : W.obj n) (p : P.obj n) :
    (transpose T X P f).app n (w, p) =
      (sHomComp X T.obj A).app n (f.app n p, T.eval.app n w) := by
  change (uncurry (𝟙 _ ≫ f ≫ (T.homIso X).hom)).app n _ = _
  rw [Category.id_comp, uncurry_homIso]
  rfl

/-- After two transposes, this comparison exchanges the two weights. -/
theorem cotensorComparison_mapHom_isIso (W : SSet.{v}) (A X : C) :
    IsIso (cotensorComparison
      ((K.cotensor W A).eval ≫ (enriched (K.cotensor J)).map (K.cotensor W A).obj A) X) := by
  let T := K.cotensor W A
  let U := K.cotensor J A
  let V := K.cotensor J T.obj
  let c := cotensorComparison (T.eval ≫ V.mapHom U) X
  apply isIso_of_yoneda_map_bijective
  intro P
  let e := ((ihom.adjunction W).homEquiv P (sHom X U.obj)).symm.trans
    (transpose U X (W ⊗ P))
  let σ : J ⊗ (W ⊗ P) ≅ W ⊗ (J ⊗ P) :=
    (α_ J W P).symm ≪≫ ((β_ J W) ⊗ᵢ Iso.refl P) ≪≫ α_ W J P
  let b := ((transpose V X P).trans (transpose T X (J ⊗ P))).trans
    (σ.symm.homCongr (Iso.refl (sHom X A)))
  suffices h : (fun f : P ⟶ sHom X V.obj ↦ f ≫ c) = e.symm ∘ b by
    change Function.Bijective (fun f : P ⟶ sHom X V.obj ↦ f ≫ c)
    rw [h]
    exact e.symm.bijective.comp b.bijective
  funext f
  apply e.injective
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  change transpose U X (W ⊗ P) (uncurry (f ≫ c)) =
    σ.hom ≫ transpose T X (J ⊗ P) (transpose V X P f) ≫ 𝟙 _
  rw [Category.comp_id]
  ext n x
  rcases x with ⟨j, w, p⟩
  refine (transpose_app U (uncurry (f ≫ c)) n j (w, p)).trans
    (Eq.trans ?_ (transpose_app T (transpose V X P f) n w (j, p)).symm)
  rw [transpose_app V f n j p]
  dsimp only [c, cotensorComparison]
  rw [uncurry_natural_left, uncurry_curry]
  change (sHomComp X U.obj A).app n
    ((sHomComp X V.obj U.obj).app n (f.app n p, (V.mapHom U).app n (T.eval.app n w)),
      U.eval.app n j) = _
  rw [assoc_app, eval_mapHom, assoc_app]

end SimplicialCotensor

open SimplicialCotensor

/-- The enriched action by any fixed weight preserves cosmological limits
and the chosen class of isofibrations. -/
def cotensorCosmological : CosmologicalFunctor K K where
  enriched := enriched (K.cotensor J)
  preservesIsofibrations hf := mapIsofibration K J _ hf
  preservesTerminal := by
    let : HasConicalTerminal SSet.{v} C := K.terminal
    exact ⟨fun {F} ↦ preservesConicalLimit K J F⟩
  preservesProducts I := by
    let : HasConicalLimitsOfShape (Discrete I) SSet.{v} C := K.products I
    exact ⟨fun {F} ↦ preservesConicalLimit K J F⟩
  preservesPullback f g hf := by
    let : HasConicalPullback SSet.{v} f g := K.pullback f g hf
    exact preservesConicalLimit K J _
  preservesTower F hF := by
    let : HasConicalLimit SSet.{v} F := K.tower F hF
    exact preservesConicalLimit K J F
  preservesCotensor := cotensorComparison_mapHom_isIso K J

open HomotopyTwoCategory FullyFaithfulLifting Bicategory

private theorem mapIdentity {M : Type*} [Bicategory M] {N : Type*} [Bicategory N]
    (F : StrictPseudofunctor M N) {a b : M} (f : a ⟶ b) :
    RightLift.mk (F.map (𝟙 a))
      ((F.mapComp (𝟙 a) f).inv ≫ F.map₂ (λ_ f).hom) =
        identityRightLift (F.map f) := by
  simp [identityRightLift, F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso]
  have cast (g : F.obj a ⟶ F.obj a) (h : g = 𝟙 (F.obj a)) :
      RightLift.mk g (eqToHom (congrArg (· ≫ F.map f) h) ≫ (λ_ (F.map f)).hom) =
        RightLift.mk (𝟙 (F.obj a)) (λ_ (F.map f)).hom := by
    subst g
    simp
  exact cast _ (F.map_id a)

/-- Representable full faithfulness survives every cosmological functor.
The test objects range over the entire target cosmos. -/
theorem fullyFaithful_cosmological {D : Type w} [Category.{v} D] [SimplicialCategory D]
    {L : InfinityCosmos D} (F : CosmologicalFunctor K L) (f : A ⟶ B)
    (hf : ∀ X : C, Nonempty (postcomp (of X) (ofHom f)).FullyFaithful) :
    ∀ Y : D, Nonempty (postcomp (of Y) (F.homotopyTwoFunctor.map (ofHom f))).FullyFaithful := by
  refine (isAbsKan_identityRightLift_iff_fullyFaithful (F.homotopyTwoFunctor.map (ofHom f))).mp ?_
  rw [← mapIdentity F.homotopyTwoFunctor (ofHom f)]
  exact F.mapRightLifting_isAbsKan f f (𝟙 A) (λ_ (ofHom f)).hom
    ((isAbsKan_identityRightLift_iff_fullyFaithful (ofHom f)).mpr hf)

/-- Local full faithfulness of the homotopy 2-functor suffices for the converse. -/
theorem fullyFaithful_cosmological_iff {D : Type w} [Category.{v} D] [SimplicialCategory D]
    {L : InfinityCosmos D} (F : CosmologicalFunctor K L)
    (hF : ∀ X Y, (F.homotopyTwoFunctor.mapFunctor X Y).FullyFaithful) (f : A ⟶ B) :
    (∀ X : C, Nonempty (postcomp (of X) (ofHom f)).FullyFaithful) ↔
    ∀ Y : D, Nonempty (postcomp (of Y) (F.homotopyTwoFunctor.map (ofHom f))).FullyFaithful := by
  refine ⟨fullyFaithful_cosmological K F f, fun hf ↦ ?_⟩
  have h := (isAbsKan_identityRightLift_iff_fullyFaithful
    (F.homotopyTwoFunctor.map (ofHom f))).mpr hf
  rw [← mapIdentity F.homotopyTwoFunctor (ofHom f)] at h
  exact (isAbsKan_identityRightLift_iff_fullyFaithful (ofHom f)).mp
    (F.reflectRightLifting_isAbsKan hF (identityRightLift (ofHom f)) h)

/-- In particular, no separate full faithfulness hypothesis on the diagram map is needed. -/
theorem fullyFaithful_cotensor (f : A ⟶ B)
    (hf : ∀ X : C, Nonempty (postcomp (of X) (ofHom f)).FullyFaithful) :
    ∀ Y : C, Nonempty (postcomp (of Y) ((action (K.cotensor J)).map (ofHom f))).FullyFaithful :=
  fullyFaithful_cosmological K (cotensorCosmological K J) f hf

namespace DiagramLimits

open AbsoluteLifting

variable {D : HomotopyTwoCategory C} (f : A ⟶ B)
    (hf : ∀ X : C, Nonempty (postcomp (of X) (ofHom f)).FullyFaithful)
    {d : D ⟶ diagrams K J A} {s : D ⟶ of A}

include hf in
/-- Proposition 2.4.7 for an arbitrary simplicially indexed family of diagrams. -/
theorem isLimit_of_mapCone (ρ : s ≫ constant K J A ⟶ d)
    (H : IsLimit K J B (d ≫ (action (K.cotensor J)).map (ofHom f)) (s ≫ ofHom f)
      (mapCone K J (ofHom f) ρ)) : IsLimit K J A d s ρ :=
  reflectRightOfFullyFaithfulSquare (diagonal_map (K.cotensor J) (ofHom f)) hf
    (fullyFaithful_cotensor K J f hf) ρ H

include hf in
/-- The specified cocone is colimiting whenever its image is. -/
theorem isColimit_of_mapCocone (η : d ⟶ s ≫ constant K J A)
    (H : IsColimit K J B (d ≫ (action (K.cotensor J)).map (ofHom f)) (s ≫ ofHom f)
      (mapCocone K J (ofHom f) η)) : IsColimit K J A d s η :=
  reflectLeftOfFullyFaithfulSquare (diagonal_map (K.cotensor J) (ofHom f)) hf
    (fullyFaithful_cotensor K J f hf) η H

end DiagramLimits

end

end LeanFormalizations.InfinityCosmos
