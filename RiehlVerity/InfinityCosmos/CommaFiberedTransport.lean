module

public import RiehlVerity.InfinityCosmos.CommaFiberedUniqueness

import RiehlVerity.InfinityCosmos.ArrowPastingFactorization
import RiehlVerity.InfinityCosmos.CommaClassification

/-!
# Transport of the weak universal property of comma objects

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.4.11, forward direction, p. 81](https://math.jhu.edu/~eriehl/elements.pdf#page=95).
The forward map of an equivalence in the enriched slice over the ordered product
encodes a cell by whiskering the chosen comma cell and transporting both endpoints.
The fibered counit identifies the pasted cells for 1-cell induction. Postcomposition
by the forward map is an equivalence of hom categories, which supplies 2-cell
induction and conservativity using the corresponding clauses for the chosen comma.

The proof follows the repository's `ArrowFiberedTransport` argument for the fibered counit
and the equivalence on hom categories. It uses Mathlib's [arrow objects and injectivity at
fixed endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L74-L102),
[transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L160)
and [the functor on arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L359)
by Markus Himmel (copyright (c) 2020 Markus Himmel).
The [whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L81-L105),
[postcomposition and its associator](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L495),
and [its right unitor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L518-L522)
are by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).
The [strict bicategory equations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L55)
and [whiskering of equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L74-L78)
are by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno).
The [composition of equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
The [action on isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L481-L487)
and [criterion for a functor to be an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Equivalence.lean#L588-L610)
are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
[Surjectivity of a full functor on morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L73-L75)
is by Kim Morrison (copyright (c) 2018 Kim Morrison).
[Reflection by fully faithful functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L42-L58)
is by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta).
The [binary product lift and its projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L82-L104)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits SimplicialCategory
open scoped Bicategory

universe w v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

private theorem arrow_mk_transport {H : Type*} [Category H] {s t s' t' : H}
    (τ : s ⟶ t) (hs : s' = s) (ht : t' = t) :
    Arrow.mk (eqToHom hs ≫ τ ≫ eqToHom ht.symm) = Arrow.mk τ :=
  (Arrow.mk_eq_mk_iff _ _).mpr ⟨hs, ht, rfl⟩

private theorem square_transport {H : Type*} [Category H] {s t s' t' u v u' v' : H}
    {α : s ⟶ t} {α' : s' ⟶ t'} {β : u ⟶ v} {β' : u' ⟶ v'}
    {τ₀ : s ⟶ s'} {τ₁ : t ⟶ t'} {σ₀ : u ⟶ u'} {σ₁ : v ⟶ v'}
    (h : Arrow.mk α = Arrow.mk β) (h' : Arrow.mk α' = Arrow.mk β')
    (h₀ : Arrow.mk τ₀ = Arrow.mk σ₀) (h₁ : Arrow.mk τ₁ = Arrow.mk σ₁)
    (w : α ≫ τ₁ = τ₀ ≫ α') : β ≫ σ₁ = σ₀ ≫ β' := by
  have hu : s = u := congrArg Arrow.left h
  have hv : t = v := congrArg Arrow.right h
  have hu' : s' = u' := congrArg Arrow.left h'
  have hv' : t' = v' := congrArg Arrow.right h'
  subst u v u' v'
  rwa [← (Arrow.mk_inj _ _).mp h, ← (Arrow.mk_inj _ _).mp h',
    ← (Arrow.mk_inj _ _).mp h₀, ← (Arrow.mk_inj _ _).mp h₁]

section StrictBicategory

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
  {W X Y Z : D} {a a' : W ⟶ X}

private theorem arrow_mk_leg {p : X ⟶ Y} {k : Y ⟶ Z} (τ : a ≫ p ⟶ a' ≫ p) :
    Arrow.mk ((α_ a p k).inv ≫ (τ ▷ k) ≫ (α_ a' p k).hom) = Arrow.mk (τ ▷ k) := by
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom]
  exact arrow_mk_transport _ (Bicategory.Strict.assoc a p k).symm
    (Bicategory.Strict.assoc a' p k).symm

private theorem arrow_mk_whiskerRight_comp (τ : a ⟶ a') (p : X ⟶ Y) (k : Y ⟶ Z) :
    Arrow.mk (τ ▷ (p ≫ k)) = Arrow.mk (τ ▷ p ▷ k) := by
  rw [Bicategory.whiskerRight_comp]
  exact arrow_mk_leg (τ ▷ p)

private theorem whiskerRight_comp_eqToHom (τ : a ⟶ a') (p : X ⟶ Y) (k : Y ⟶ Z)
    (e : a ≫ p = a' ≫ p) (h : τ ▷ p = eqToHom e) (e' : a ≫ (p ≫ k) = a' ≫ (p ≫ k)) :
    τ ▷ (p ≫ k) = eqToHom e' := by
  simp only [Bicategory.whiskerRight_comp, Bicategory.Strict.associator_eqToIso, eqToIso.inv,
    eqToIso.hom, h, Bicategory.eqToHom_whiskerRight, eqToHom_trans]

private theorem postcomp_isEquivalence {E T : D} (X : D) {h : E ⟶ T} {l : T ⟶ E}
    (η : 𝟙 E ≅ h ≫ l) (θ : l ≫ h ≅ 𝟙 T) :
    (Bicategory.postcomp X h).IsEquivalence :=
  Functor.IsEquivalence.mk' (Bicategory.postcomp X l)
    ((Bicategory.rightUnitorNatIso X E).symm ≪≫
      (Bicategory.postcomposing X E E).mapIso η ≪≫
      (Bicategory.associatorNatIsoLeft X h l).symm)
    (Bicategory.associatorNatIsoLeft X l h ≪≫
      (Bicategory.postcomposing X T T).mapIso θ ≪≫ Bicategory.rightUnitorNatIso X T)

end StrictBicategory

variable {M : Type u} [Category.{v} M] [SimplicialCategory M]
  {A B C E : M} {f : B ⟶ A} {g : C ⟶ A} {e₀ : E ⟶ B} {e₁ : E ⟶ C}
  (K : InfinityCosmos M)

local notation "Q" => comma K f g
local notation "p₀" => ofHom (commaP0 K f g)
local notation "p₁" => ofHom (commaP1 K f g)
local notation "φ" => commaCell K f g
local notation "R" => Slice.mk (commaProjection K f g) (isofibration_commaProjection K f g)

private theorem commaProjection_snd :
    let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
    commaProjection K f g ≫ prod.snd = commaP0 K f g := by
  let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
  dsimp only
  rw [commaProjection_eq_prod_lift, prod.lift_snd]

private theorem commaProjection_fst :
    let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
    commaProjection K f g ≫ prod.fst = commaP1 K f g := by
  let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
  dsimp only
  rw [commaProjection_eq_prod_lift, prod.lift_fst]

private theorem arrow_mk_commaPastedCell {X : M} {b : of X ⟶ of B} {c : of X ⟶ of C}
    (a : CommaMap K f g b c) :
    Arrow.mk (commaPastedCell K f g b c a) = Arrow.mk (a.hom ◁ φ) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ φ) _

private theorem slice_leg_eq :
    let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
    ∀ {he : K.isofibrations (prod.lift e₁ e₀)}
      (h : of (Slice.mk (prod.lift e₁ e₀) he) ⟶ of R),
      ofHom h.left ≫ p₀ = ofHom e₀ ∧ ofHom h.left ≫ p₁ = ofHom e₁ := by
  let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
  dsimp only
  intro he h
  let k : E ⟶ Q := h.left
  have w : k ≫ commaProjection K f g = prod.lift e₁ e₀ := Slice.triangle h
  constructor
  · change k ≫ commaP0 K f g = e₀
    rw [← commaProjection_snd K, ← Category.assoc, w, prod.lift_snd]
  · change k ≫ commaP1 K f g = e₁
    rw [← commaProjection_fst K, ← Category.assoc, w, prod.lift_fst]

private theorem counit_pasting_eq :
    let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
    ∀ {P : K.Slice (C ⨯ B)} (equiv : Bicategory.Equivalence (of P) (of R)),
      Arrow.mk ((ofHom equiv.inv.left ≫ ofHom equiv.hom.left) ◁ φ) = Arrow.mk φ := by
  let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
  dsimp only
  intro P equiv
  let a : of Q ⟶ of Q := ofHom equiv.inv.left ≫ ofHom equiv.hom.left
  let θ : a ≅ 𝟙 (of Q) := (Slice.ambient R R).mapIso equiv.counit
  let p := ofHom (commaProjection K f g)
  have hOver : θ.hom ▷ p = eqToHom _ := Slice.ambient_over equiv.counit.hom
  have ha : a ≫ p = p := Slice.triangle (equiv.inv ≫ equiv.hom)
  have hp₀ : p ≫ ofHom (prod.snd : C ⨯ B ⟶ B) = p₀ := commaProjection_snd K
  have hp₁ : p ≫ ofHom (prod.fst : C ⨯ B ⟶ C) = p₁ := commaProjection_fst K
  have leg {U : M} {r : of Q ⟶ of U} {q : of (C ⨯ B) ⟶ of U} (hr : p ≫ q = r) :
      a ≫ r = r := by
    rw [← hr, ← Bicategory.Strict.assoc, ha]
  have over_leg {U : M} {r : of Q ⟶ of U} {q : of (C ⨯ B) ⟶ of U} (hr : p ≫ q = r)
      (e : a ≫ r = 𝟙 (of Q) ≫ r) : θ.hom ▷ r = eqToHom e := by
    subst r
    exact whiskerRight_comp_eqToHom θ.hom p q _ hOver e
  let m : CommaMap K f g p₀ p₁ := ⟨a, leg hp₀, leg hp₁⟩
  let n : CommaMap K f g p₀ p₁ := ⟨𝟙 (of Q), Bicategory.Strict.id_comp _,
    Bicategory.Strict.id_comp _⟩
  -- The counit is over the ordered product, so its two projections are transports of identities.
  have hfib : CommaFiberedIso K f g p₀ p₁ m n :=
    ⟨θ, over_leg hp₀ _, over_leg hp₁ _⟩
  have h := congrArg Arrow.mk ((commaFiberedIso_iff_commaPastedCell_eq K f g p₀ p₁).mp hfib)
  rw [arrow_mk_commaPastedCell, arrow_mk_commaPastedCell] at h
  refine h.trans ((Arrow.mk_eq_mk_iff _ _).mpr
    ⟨Bicategory.Strict.id_comp _, Bicategory.Strict.id_comp _, ?_⟩)
  simpa only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv] using
    Bicategory.id_whiskerLeft φ

/-- Every cell encoded by the specified forward map of the fibered equivalence satisfies all
three weak comma clauses. -/
theorem commaFiberedTransport_isWeakCommaCone :
    let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
    ∀ (he : K.isofibrations (prod.lift e₁ e₀))
      (equiv : Bicategory.Equivalence (of (Slice.mk (prod.lift e₁ e₀) he)) (of R))
      (ε : ofHom (e₀ ≫ f) ⟶ ofHom (e₁ ≫ g)),
      Arrow.mk ε = Arrow.mk (ofHom equiv.hom.left ◁ φ) → IsWeakCommaCone ε := by
  let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
  dsimp only
  intro he equiv ε hε
  let h : of E ⟶ of Q := ofHom equiv.hom.left
  let k : Q ⟶ E := equiv.inv.left
  let l : of Q ⟶ of E := ofHom k
  obtain ⟨hh₀, hh₁⟩ := slice_leg_eq K equiv.hom
  have hl : k ≫ prod.lift e₁ e₀ = commaProjection K f g :=
    Slice.triangle equiv.inv
  have hl₀ : l ≫ ofHom e₀ = p₀ := by
    change k ≫ e₀ = commaP0 K f g
    rw [← commaProjection_snd K]
    simpa only [Category.assoc, prod.lift_snd] using
      congrArg (· ≫ (prod.snd : C ⨯ B ⟶ B)) hl
  have hl₁ : l ≫ ofHom e₁ = p₁ := by
    change k ≫ e₁ = commaP1 K f g
    rw [← commaProjection_fst K]
    simpa only [Category.assoc, prod.lift_fst] using
      congrArg (· ≫ (prod.fst : C ⨯ B ⟶ C)) hl
  have hEquiv (X : M) : (Bicategory.postcomp (of X) h).IsEquivalence :=
    postcomp_isEquivalence (of X) ((Slice.ambient _ _).mapIso equiv.unit)
      ((Slice.ambient _ _).mapIso equiv.counit)
  have hPaste {X : M} (a : of X ⟶ of E) : Arrow.mk (a ◁ ε) = Arrow.mk ((a ≫ h) ◁ φ) :=
    Functor.congr_obj (arrowPasting_factorization (of X) h φ hε) a
  constructor
  · intro X b c α
    obtain ⟨a, ha₀, ha₁, ha⟩ := comma_oneCellInduction K f g b c α
    have hComp : Arrow.mk ((l ≫ h) ◁ φ) = Arrow.mk φ := counit_pasting_eq K equiv
    have hObj : Arrow.mk (a ◁ φ) = Arrow.mk ((a ≫ (l ≫ h)) ◁ φ) :=
      Functor.congr_obj (arrowPasting_factorization (of X) (l ≫ h) φ hComp.symm) a
    refine ⟨a ≫ l, ?_, ?_, (hPaste (a ≫ l)).trans ?_⟩
    · rw [Bicategory.Strict.assoc, hl₀, ha₀]
    · rw [Bicategory.Strict.assoc, hl₁, ha₁]
    · exact (congrArg (fun t ↦ Arrow.mk (t ◁ φ)) (Bicategory.Strict.assoc a l h)).trans
        (hObj.symm.trans ha)
  · intro X a a' τ₀ τ₁ w
    let F := Bicategory.postcomp (of X) h
    let : F.IsEquivalence := hEquiv X
    have leg {U : M} {p : of Q ⟶ of U} {e : of E ⟶ of U} (hp : h ≫ p = e)
        (s : of X ⟶ of E) : (s ≫ h) ≫ p = s ≫ e :=
      (Bicategory.Strict.assoc s h p).trans (congrArg (s ≫ ·) hp)
    -- Move the given leg cells to the projections of the maps into the chosen comma object.
    let σ₀ := eqToHom (leg hh₀ a) ≫ τ₀ ≫ eqToHom (leg hh₀ a').symm
    let σ₁ := eqToHom (leg hh₁ a) ≫ τ₁ ≫ eqToHom (leg hh₁ a').symm
    have hLeg {U V : M} {p : of Q ⟶ of U} {e : of E ⟶ of U} (hp : h ≫ p = e)
        (k : of U ⟶ of V) (τ : a ≫ e ⟶ a' ≫ e) :
        Arrow.mk ((α_ a e k).inv ≫ (τ ▷ k) ≫ (α_ a' e k).hom) =
          Arrow.mk ((α_ (a ≫ h) p k).inv ≫
            ((eqToHom (leg hp a) ≫ τ ≫ eqToHom (leg hp a').symm) ▷ k) ≫
            (α_ (a' ≫ h) p k).hom) := by
      rw [arrow_mk_leg, arrow_mk_leg]
      exact congrArg (Bicategory.postcomp (of X) k).mapArrow.obj
        (arrow_mk_transport τ (leg hp a) (leg hp a')).symm
    obtain ⟨σ, hσ₀, hσ₁⟩ := comma_twoCellInduction K f g σ₀ σ₁
      (square_transport (hPaste a) (hPaste a') (hLeg hh₀ (ofHom f) τ₀)
        (hLeg hh₁ (ofHom g) τ₁) w)
    -- Fullness lifts the resulting cell back along the given forward map.
    obtain ⟨τ, hτ⟩ := F.map_surjective σ
    change τ ▷ h = σ at hτ
    have lift_leg {U : M} {p : of Q ⟶ of U} {e : of E ⟶ of U} (hp : h ≫ p = e)
        (s : a ≫ e ⟶ a' ≫ e)
        (hs : σ ▷ p = eqToHom (leg hp a) ≫ s ≫ eqToHom (leg hp a').symm) :
        τ ▷ e = s := by
      apply (Arrow.mk_inj _ _).mp
      refine (congrArg (fun k ↦ Arrow.mk (τ ▷ k)) hp.symm).trans ?_
      erw [arrow_mk_whiskerRight_comp, hτ, hs]
      exact arrow_mk_transport s (leg hp a) (leg hp a')
    exact ⟨τ, lift_leg hh₀ τ₀ hσ₀, lift_leg hh₁ τ₁ hσ₁⟩
  · intro X a a' τ h₀ h₁
    let F := Bicategory.postcomp (of X) h
    let : F.IsEquivalence := hEquiv X
    have projected_iso {U : M} {p : of Q ⟶ of U} {e : of E ⟶ of U}
        (hp : h ≫ p = e) (he : IsIso (τ ▷ e)) : IsIso (τ ▷ h ▷ p) := by
      have hh := arrow_mk_whiskerRight_comp τ h p
      rw [hp] at hh
      obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp hh.symm
      rw [h]
      infer_instance
    have : IsIso (F.map τ) :=
      comma_twoCellConservativity K f g (τ ▷ h) (projected_iso hh₀ h₀) (projected_iso hh₁ h₁)
    exact isIso_of_reflects_iso τ F

/-- The forward map of a fibered equivalence to the chosen comma projection encodes a
2-cell satisfying the three weak comma clauses. -/
theorem commaFiberedTransport :
    let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
    ∀ (he : K.isofibrations (prod.lift e₁ e₀))
      (equiv : Bicategory.Equivalence (of (Slice.mk (prod.lift e₁ e₀) he)) (of R)),
      ∃ ε : ofHom (e₀ ≫ f) ⟶ ofHom (e₁ ≫ g),
        Arrow.mk ε = Arrow.mk (ofHom equiv.hom.left ◁ φ) ∧ IsWeakCommaCone ε := by
  let : HasBinaryProducts M := SimplicialBinaryProduct.hasBinaryProducts K
  dsimp only
  intro he equiv
  obtain ⟨h₀, h₁⟩ := slice_leg_eq K equiv.hom
  let a : CommaMap K f g (ofHom e₀) (ofHom e₁) := ⟨ofHom equiv.hom.left, h₀, h₁⟩
  let ε := commaPastedCell K f g (ofHom e₀) (ofHom e₁) a
  have hε : Arrow.mk ε = Arrow.mk (ofHom equiv.hom.left ◁ φ) :=
    arrow_mk_commaPastedCell K a
  exact ⟨ε, hε, commaFiberedTransport_isWeakCommaCone K he equiv ε hε⟩

end LeanFormalizations.InfinityCosmos
