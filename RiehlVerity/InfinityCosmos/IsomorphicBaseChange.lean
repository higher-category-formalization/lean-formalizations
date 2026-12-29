module

public import RiehlVerity.InfinityCosmos.PullbackWeakUniversalProperty
public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryIsofibration
public import RiehlVerity.InfinityCosmos.FiberedEquivalence

/-!
# Changing base along an invertible 2-cell

[Riehl–Verity, *Elements of ∞-Category Theory*, Exercise 3.3.i,
p.76](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=90).

Lift the specified isomorphism and its inverse independently, then
use the three clauses of Proposition 3.3.1. A round trip lies over an
identity because the projected isomorphisms cancel. Proposition 3.6.4(ii)
retains the forward comparison when lifting the equivalence to the slice.

Mathlib [bicategorical whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L79-L112)
by Yuma Mizuno (copyright 2021) and [arrow equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L168)
by Markus Himmel (copyright 2020). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

private theorem compose_arrows {D : Type*} [Category D]
    {a b c a' b' c' : D} {i : a ⟶ b} {j : b ⟶ c} {i' : a' ⟶ b'} {j' : b' ⟶ c'}
    (hi : Arrow.mk i = Arrow.mk i') (hj : Arrow.mk j = Arrow.mk j') :
    Arrow.mk (i ≫ j) = Arrow.mk (i' ≫ j') := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp hi
  obtain ⟨_, rfl, k⟩ := (Arrow.mk_eq_mk_iff _ _).mp hj
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h k
  rw [h, k]

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {A B E P P' : C} {f f' : A ⟶ B} {p : E ⟶ B}
  {q : P ⟶ A} {g : P ⟶ E} {q' : P' ⟶ A} {g' : P' ⟶ E}

private theorem transport_leg (K : InfinityCosmos C) (hp : K.isofibrations p)
    (sq : IsPullback q g f p) (sq' : IsPullback q' g' f' p)
    (α : ofHom f ≅ ofHom f') :
    ∃ (s : of P ⟶ of P') (_ : s ≫ ofHom q' = ofHom q)
      (β : ofHom g ≅ s ≫ ofHom g'),
      Arrow.mk (β.hom ▷ ofHom p) = Arrow.mk (ofHom q ◁ α.hom) := by
  have e : ofHom g ≫ ofHom p = ofHom q ≫ ofHom f := sq.w.symm
  obtain ⟨d, hd, β, hβ⟩ := exists_liftIso_of_isofibration K hp
    (eqToIso e ≪≫ Bicategory.whiskerLeftIso (ofHom q) α)
  obtain ⟨s, ⟨hs, hs'⟩, _⟩ := pullback_oneCellInduction sq' (ofHom q) d hd.symm
  subst d
  refine ⟨s, hs, β, ?_⟩
  have h := congrArg (fun i ↦ Arrow.mk i.hom) hβ
  simpa only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    eqToIso.hom, Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_eqToHom_comp] using h

private theorem transport_cancel (K : InfinityCosmos C) (hp : K.isofibrations p)
    (sq : IsPullback q g f p) (α : ofHom f ≅ ofHom f')
    {s : of P ⟶ of P'} {t : of P' ⟶ of P}
    (hs : s ≫ ofHom q' = ofHom q) (ht : t ≫ ofHom q = ofHom q')
    (β : ofHom g ≅ s ≫ ofHom g') (γ : ofHom g' ≅ t ≫ ofHom g)
    (hβ : Arrow.mk (β.hom ▷ ofHom p) = Arrow.mk (ofHom q ◁ α.hom))
    (hγ : Arrow.mk (γ.hom ▷ ofHom p) = Arrow.mk (ofHom q' ◁ α.inv)) :
    Nonempty (𝟙 (of P) ≅ s ≫ t) := by
  have hq : 𝟙 (of P) ≫ ofHom q = (s ≫ t) ≫ ofHom q := by
    rw [Bicategory.Strict.id_comp, Bicategory.Strict.assoc, ht, hs]
  have hw : Arrow.mk ((s ◁ γ.hom) ▷ ofHom p) = Arrow.mk (ofHom q ◁ α.inv) := by
    have m := congrArg (fun a ↦ Arrow.mk (s ◁ a.hom)) hγ
    rw [← hs, Bicategory.comp_whiskerLeft, Bicategory.whisker_assoc]
    simpa only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom] using! m
  let δ := (λ_ (ofHom g)) ≪≫ β ≪≫ Bicategory.whiskerLeftIso s γ ≪≫ (α_ s t (ofHom g)).symm
  have over : Arrow.mk (eqToHom hq ▷ ofHom f) = Arrow.mk (δ.hom ▷ ofHom p) := by
    have hc := compose_arrows hβ hw
    rw [← Bicategory.whiskerLeft_comp, α.hom_inv_id, Bicategory.whiskerLeft_id] at hc
    simp only [δ, Iso.trans_hom, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.associator_eqToIso, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
      Arrow.arrow_mk_eqToHom_comp]
    rw [← Category.assoc, Arrow.arrow_mk_comp_eqToHom, hc]
    have e := congrArg (fun a ↦ a ≫ ofHom f) (Bicategory.Strict.id_comp (ofHom q))
    apply (Arrow.mk_eq_mk_iff _ _).mpr
    refine ⟨e, (congrArg (fun a ↦ a ≫ ofHom f) hq).symm.trans e, ?_⟩
    simp only [Category.id_comp, eqToHom_trans]
  obtain ⟨τ, hτ, hτ'⟩ := pullback_twoCellInduction K sq hp (eqToHom hq) δ.hom over
  have : IsIso (τ ▷ ofHom q) := by rw [hτ]; infer_instance
  have : IsIso (τ ▷ ofHom g) := by rw [hτ']; infer_instance
  have : IsIso τ := pullback_twoCellConservativity K sq hp τ
  exact ⟨asIso τ⟩

/-- Elements 3.3.i. The equivalence in the enriched slice retains a
forward map whose second projection realizes the given isomorphism. -/
theorem exists_fiberedEquivalence_of_isomorphicBaseChange
    (K : InfinityCosmos C) (hp : K.isofibrations p)
    (sq : IsPullback q g f p) (sq' : IsPullback q' g' f' p)
    (α : ofHom f ≅ ofHom f') :
    ∃ (s : P ⟶ P') (hs : s ≫ q' = q) (β : ofHom g ≅ ofHom s ≫ ofHom g'),
      Arrow.mk (β.hom ▷ ofHom p) = Arrow.mk (ofHom q ◁ α.hom) ∧
      ∃ e : Bicategory.Equivalence
          (of (Slice.mk q (K.isofibration_of_isPullback sq.flip hp)))
          (of (Slice.mk q' (K.isofibration_of_isPullback sq'.flip hp))),
        e.hom = ofHom (Slice.homMk s hs) := by
  obtain ⟨s, hs, β, hβ⟩ := transport_leg K hp sq sq' α
  obtain ⟨t, ht, γ, hγ⟩ := transport_leg K hp sq' sq α.symm
  obtain ⟨η⟩ := transport_cancel K hp sq α hs ht β γ hβ hγ
  obtain ⟨ε⟩ := transport_cancel K hp sq' α.symm ht hs γ β hγ hβ
  let a : Slice.mk q (K.isofibration_of_isPullback sq.flip hp) ⟶
      Slice.mk q' (K.isofibration_of_isPullback sq'.flip hp) := Slice.homMk s hs
  obtain ⟨_, d, _, _, _, hd, _⟩ := Slice.reflectsEquivalence a η ε.symm
  exact ⟨s, hs, β, hβ, d, hd⟩

end LeanFormalizations.InfinityCosmos
