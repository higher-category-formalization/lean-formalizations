module

public import RiehlVerity.InfinityCosmos.FullyFaithfulLifting
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryBinaryProduct

/-!
# Internal powers of fully faithful functors

The internal-power step in the proof of Riehl–Verity,
[*Elements of ∞-Category Theory*, Proposition 2.4.7](https://math.jhu.edu/~eriehl/elements.pdf#page=76),
follows in a cartesian closed ∞-cosmos from the transposition isomorphisms of native
hom-categories. These isomorphisms identify postcomposition by `f` at `X ⨯ J` with
postcomposition by its internal power at `X`. The absolute identity self-lifting tests of
[Exercise 2.3.v](https://math.jhu.edu/~eriehl/elements.pdf#page=72) then transfer to the power.

We use these Mathlib APIs.

* Kim Morrison (copyright (c) 2021) defines the [composition law for enriched functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L295-L307).
  Joël Riou (copyright (c) 2024) defines [enriched postcomposition and its composition law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L95-L116).
* Michael Jendrusch, Kim Morrison, Bhavik Mehta and Jakob von Raumer (copyright (c) 2018
  Michael Jendrusch) give the [tensor and right-unitor identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Category.lean#L327-L356).
  Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison) give the
  [identity law for product maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L158-L160).
* Yuma Mizuno (copyright (c) 2021) defines [postcomposition in a bicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L480).
  Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and Emily Riehl)
  give the [homotopy category functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L606-L613).
* Yury Kudryashov (copyright (c) 2019) gives the [equivalence from an isomorphism in `Cat`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L376-L381).
  Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn (copyright (c) 2017
  Kim Morrison) give the [full faithfulness of an equivalence and its inverse](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Equivalence.lean#L532-L540).
  Kim Morrison (copyright (c) 2018) gives [composition of fully faithful functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L224-L227).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched MonoidalCategory SimplicialCategory

universe u v

namespace LeanFormalizations.InfinityCosmos.InternalPowerFullyFaithful

open HomotopyTwoCategory FullyFaithfulLifting

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- An enriched functor commutes with postcomposition by an ordinary map. -/
private theorem map_postcompose (F : EnrichedFunctor SSet.{v} C C)
    (X : C) {A B : C} (f : A ⟶ B) :
    eHomWhiskerLeft SSet.{v} X f ≫ F.map X B =
      F.map X A ≫ eHomWhiskerLeft SSet.{v} (F.obj X) ((underlyingFunctor F).map f) := by
  let g : F.obj A ⟶ F.obj B := (underlyingFunctor F).map f
  change eHomWhiskerLeft SSet.{v} X f ≫ F.map X B =
    F.map X A ≫ eHomWhiskerLeft SSet.{v} (F.obj X) g
  have h : eHomEquiv SSet.{v} g = eHomEquiv SSet.{v} f ≫ F.map A B :=
    Equiv.apply_symm_apply (eHomEquiv SSet.{v}) _
  simp only [eHomWhiskerLeft, Category.assoc, F.map_comp, whiskerLeft_comp_tensorHom_assoc,
    rightUnitor_inv_comp_tensorHom_assoc, h]

variable [HasBinaryProducts C] {K : InfinityCosmos C} (S : CartesianClosed K)
  {A B : C}

/-- Uncurrying commutes with enriched postcomposition by the power of `f`. -/
private theorem uncurry_postcompose (X J : C) (f : A ⟶ B) :
    eHomWhiskerLeft SSet.{v} X ((underlyingFunctor (S.fixedExponent J)).map f) ≫
        ((S.exponential J B).homIso X).hom =
      ((S.exponential J A).homIso X).hom ≫ eHomWhiskerLeft SSet.{v} (X ⨯ J) f := by
  let F := SimplicialBinaryProduct.fixedRight K J
  let T := S.exponential J A
  let U := S.exponential J B
  let p : T.obj ⟶ U.obj := (underlyingFunctor (S.fixedExponent J)).map f
  have hp : p = T.action U (𝟙 J) f := SimplicialExponential.fixedExponent_map (S.exponential J) f
  let q : T.obj ⨯ J ⟶ U.obj ⨯ J := (underlyingFunctor F).map p
  have hq : q = prod.map p (𝟙 J) := SimplicialBinaryProduct.fixedRight_map K J p
  have heval : q ≫ U.eval = T.eval ≫ f := by
    rw [hq, hp, T.action_evaluate U, prod.map_id_id, Category.id_comp]
  let productMap (V : C) : sHom X V ⟶ sHom (X ⨯ J) (V ⨯ J) := F.map X V
  have hmap := map_postcompose F X p
  change eHomWhiskerLeft SSet.{v} X p ≫ productMap U.obj =
    productMap T.obj ≫ eHomWhiskerLeft SSet.{v} (X ⨯ J) q at hmap
  change eHomWhiskerLeft SSet.{v} X p ≫
      (productMap U.obj ≫ eHomWhiskerLeft SSet.{v} (X ⨯ J) U.eval) =
    (productMap T.obj ≫ eHomWhiskerLeft SSet.{v} (X ⨯ J) T.eval) ≫
      eHomWhiskerLeft SSet.{v} (X ⨯ J) f
  rw [← Category.assoc, hmap]
  simp only [Category.assoc, ← eHomWhiskerLeft_comp, heval]

/-- Currying commutes with enriched postcomposition by `f` and its power. -/
private theorem transpose_postcompose (X J : C) (f : A ⟶ B) :
    (S.transpose X J A).hom ≫
        eHomWhiskerLeft SSet.{v} X ((underlyingFunctor (S.fixedExponent J)).map f) =
      eHomWhiskerLeft SSet.{v} (X ⨯ J) f ≫ (S.transpose X J B).hom := by
  apply (cancel_mono ((S.exponential J B).homIso X).hom).mp
  let T := (S.exponential J A).homIso X
  let U := (S.exponential J B).homIso X
  let p : (S.exponential J A).obj ⟶ (S.exponential J B).obj :=
    (underlyingFunctor (S.fixedExponent J)).map f
  have h := uncurry_postcompose S X J f
  change eHomWhiskerLeft SSet.{v} X p ≫ U.hom =
    T.hom ≫ eHomWhiskerLeft SSet.{v} (X ⨯ J) f at h
  change (T.inv ≫ eHomWhiskerLeft SSet.{v} X p) ≫ U.hom = (_ ≫ U.inv) ≫ U.hom
  rw [Category.assoc, h, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Transposition commutes with actual postcomposition by the fixed-exponent power map,
as an equality of functors of native hom-categories. -/
theorem postcomp_transposeIso (X J : C) (f : A ⟶ B) :
    (transposeIso S X J A).hom.toFunctor ⋙
        Bicategory.postcomp (of X) (ofHom ((underlyingFunctor (S.fixedExponent J)).map f)) =
      Bicategory.postcomp (of (X ⨯ J)) (ofHom f) ⋙ (transposeIso S X J B).hom.toFunctor := by
  let := K.functorSpaceQuasicategory X (S.exponential J A).obj
  let := K.functorSpaceQuasicategory (X ⨯ J) A
  apply homFunctor_comp_injective X (S.exponential J B).obj
  let p : (S.exponential J A).obj ⟶ (S.exponential J B).obj :=
    (underlyingFunctor (S.fixedExponent J)).map f
  change ((transposeIso S X J A).hom.toFunctor ⋙ Bicategory.postcomp (of X) (ofHom p)) ⋙
      homFunctor X (S.exponential J B).obj =
    (Bicategory.postcomp (of (X ⨯ J)) (ofHom f) ⋙ (transposeIso S X J B).hom.toFunctor) ⋙
      homFunctor X (S.exponential J B).obj
  rw [Functor.assoc, postcomp_comp_homFunctor X p, postcomposition, ← Functor.assoc,
    transposeIso_hom_comp_homFunctor, Functor.assoc (Bicategory.postcomp _ _),
    transposeIso_hom_comp_homFunctor, ← Functor.assoc (Bicategory.postcomp _ _),
    postcomp_comp_homFunctor, postcomposition]
  simp only [Functor.assoc]
  have h := transpose_postcompose S X J f
  change (S.transpose X J A).hom ≫ eHomWhiskerLeft SSet.{v} X p =
    eHomWhiskerLeft SSet.{v} (X ⨯ J) f ≫ (S.transpose X J B).hom at h
  have hh := congrArg (fun m ↦ SSet.hoFunctor.map m) h
  rw [SSet.hoFunctor.map_comp, SSet.hoFunctor.map_comp] at hh
  exact congrArg (fun m ↦ homFunctor (X ⨯ J) A ⋙ m.toFunctor) hh

/-- Every internal power of a representably fully faithful map is representably fully faithful. -/
theorem fullyFaithful_fixedExponent (J : C) (f : A ⟶ B)
    (hf : ∀ Y : C, Nonempty (Bicategory.postcomp (of Y) (ofHom f)).FullyFaithful) :
    ∀ X : C, Nonempty (Bicategory.postcomp (of X)
      (ofHom ((underlyingFunctor (S.fixedExponent J)).map f))).FullyFaithful := by
  intro X
  obtain ⟨h⟩ := hf (X ⨯ J)
  let a := transposeIso S X J A
  let b := transposeIso S X J B
  have hab := postcomp_transposeIso S X J f
  have hh : (a.hom.toFunctor ⋙ Bicategory.postcomp (of X)
      (ofHom ((underlyingFunctor (S.fixedExponent J)).map f))).FullyFaithful :=
    hab.symm ▸ h.comp (Cat.equivOfIso b).fullyFaithfulFunctor
  have ha : a.inv.toFunctor ⋙ a.hom.toFunctor = 𝟭 _ := congrArg Cat.Hom.toFunctor a.inv_hom_id
  have hc := (Cat.equivOfIso a).fullyFaithfulInverse.comp hh
  change (a.inv.toFunctor ⋙ (a.hom.toFunctor ⋙ _)).FullyFaithful at hc
  rw [← Functor.assoc, ha, Functor.id_comp] at hc
  exact ⟨hc⟩

/-- Internal powers preserve the absolute right self-lift exhibited by the identity. -/
theorem isAbsKan_identityRightLift_fixedExponent (J : C) (f : A ⟶ B)
    (hf : Nonempty (Bicategory.RightLift.IsAbsKan (identityRightLift (ofHom f)))) :
    Nonempty (Bicategory.RightLift.IsAbsKan
      (identityRightLift (ofHom ((underlyingFunctor (S.fixedExponent J)).map f)))) :=
  (isAbsKan_identityRightLift_iff_fullyFaithful _).2 (by
    intro X
    exact fullyFaithful_fixedExponent S J f
      (fun Y ↦ (isAbsKan_identityRightLift_iff_fullyFaithful _).1 hf (of Y)) X)

/-- Internal powers preserve the absolute left self-lift exhibited by the identity. -/
theorem isAbsKan_identityLeftLift_fixedExponent (J : C) (f : A ⟶ B)
    (hf : Nonempty (Bicategory.LeftLift.IsAbsKan (identityLeftLift (ofHom f)))) :
    Nonempty (Bicategory.LeftLift.IsAbsKan
      (identityLeftLift (ofHom ((underlyingFunctor (S.fixedExponent J)).map f)))) :=
  (isAbsKan_identityLeftLift_iff_fullyFaithful _).2 (by
    intro X
    exact fullyFaithful_fixedExponent S J f
      (fun Y ↦ (isAbsKan_identityLeftLift_iff_fullyFaithful _).1 hf (of Y)) X)

end LeanFormalizations.InfinityCosmos.InternalPowerFullyFaithful
