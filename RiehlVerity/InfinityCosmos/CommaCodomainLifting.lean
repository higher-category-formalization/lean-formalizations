module

public import RiehlVerity.InfinityCosmos.CommaClassification
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingRestriction

/-!
# Absolute liftings through the codomain of a right representation

[Elements, Proposition 3.6.14](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=111).
Use weak comma induction directly. The comparison functor is full and
conservative, so one cannot simply read uniqueness off the two projections.
Instead take a factor at the generic comma cell. Its naturality determines
all other factors up to composition with an invertible endomorphism.

Mathlib [whiskering and exchange](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean)
and [strictness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean)
by Yuma Mizuno (copyright 2021, 2022),
[right Kan liftings](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L244-L329)
by Yuma Mizuno (copyright 2023),
[arrow equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean)
by Markus Himmel (copyright 2020),
[equality transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean)
by Reid Barton and Kim Morrison (copyright 2018), and
[isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn (copyright
2017 Kim Morrison). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.CommaCodomainLifting

open HomotopyTwoCategory AbsoluteLifting

noncomputable section

section Pasting

variable {M : Type*} [Bicategory M] {A B C P X : M} {f : B ⟶ A} {g : C ⟶ A}
    {q : P ⟶ B} {p : P ⟶ C} (φ : q ≫ f ⟶ p ≫ g)

-- Normalize the legs as in CommaRightSection, keeping the test object arbitrary.
private def paste (x : X ⟶ P) : (x ≫ q) ≫ f ⟶ (x ≫ p) ≫ g :=
  (α_ x q f).hom ≫ x ◁ φ ≫ (α_ x p g).inv

private theorem square {x y : X ⟶ P} (l : x ≫ q ⟶ y ≫ q) (r : x ≫ p ⟶ y ≫ p)
    (h : paste φ x ≫ r ▷ g = l ▷ f ≫ paste φ y) :
    (x ◁ φ) ≫ ((α_ x p g).inv ≫ (r ▷ g) ≫ (α_ y p g).hom) =
      ((α_ x q f).inv ≫ (l ▷ f) ≫ (α_ y q f).hom) ≫ (y ◁ φ) := by
  apply (cancel_epi (α_ x q f).hom).mp
  apply (cancel_mono (α_ y p g).inv).mp
  simpa only [paste, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h

private theorem paste_eq [Strict M] (x : X ⟶ P)
    (χ : (x ≫ q) ≫ f ⟶ (x ≫ p) ≫ g) (e : Arrow.mk (x ◁ φ) = Arrow.mk χ) :
    paste φ x = χ := by
  obtain ⟨l, r, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp e
  simp only [paste, h, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

variable {i : C ⟶ B} {ε : i ≫ f ⟶ g} (δ : q ⟶ p ≫ i)

private def component (x : X ⟶ P) {b : X ⟶ B} {c : X ⟶ C}
    (l : x ≫ q = b) (r : x ≫ p = c) : b ⟶ c ≫ i :=
  eqToHom l.symm ≫ x ◁ δ ≫ (α_ x p i).inv ≫ eqToHom r ▷ i

private theorem component_factor (h : rightFactor (RightLift.mk i ε) p q δ = φ)
    [Strict M] (x : X ⟶ P) {b : X ⟶ B} {c : X ⟶ C}
    (l : x ≫ q = b) (r : x ≫ p = c) (χ : b ≫ f ⟶ c ≫ g)
    (e : Arrow.mk (x ◁ φ) = Arrow.mk χ) :
    rightFactor (RightLift.mk i ε) c b (component δ x l r) = χ := by
  subst b c
  rw [← paste_eq φ x χ e, ← h]
  simp only [component, rightFactor, RightLift.whisker_counit, paste, eqToHom_refl,
    id_whiskerRight, Category.id_comp, Category.comp_id]
  bicategory

private theorem natural [Strict M] (x y : X ⟶ P) {b b' : X ⟶ B} {c c' : X ⟶ C}
    (l : x ≫ q = b) (r : x ≫ p = c) (l' : y ≫ q = b') (r' : y ≫ p = c')
    (χ : b ≫ f ⟶ c ≫ g) (χ' : b' ≫ f ⟶ c' ≫ g)
    (e : Arrow.mk (x ◁ φ) = Arrow.mk χ) (e' : Arrow.mk (y ◁ φ) = Arrow.mk χ')
    (s : b ⟶ b') (t : c ⟶ c') (w : χ ≫ t ▷ g = s ▷ f ≫ χ')
    (full : ∀ (u : x ≫ q ⟶ y ≫ q) (v : x ≫ p ⟶ y ≫ p),
      paste φ x ≫ v ▷ g = u ▷ f ≫ paste φ y →
      ∃ τ : x ⟶ y, τ ▷ q = u ∧ τ ▷ p = v) :
    component δ x l r ≫ t ▷ i = s ≫ component δ y l' r' := by
  subst b b' c c'
  rw [← paste_eq φ x χ e, ← paste_eq φ y χ' e'] at w
  obtain ⟨τ, rfl, rfl⟩ := full s t w
  simp only [component, eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
  simp only [whiskerRight_comp_symm τ p i, Category.assoc, Iso.inv_hom_id_assoc,
    whisker_exchange_assoc]

-- Choose δ over the generic cell. Any two factors become equal after
-- composition with its component at the restricted counit.
private theorem upgrade_aux [Strict M]
    (one : ∀ {Y : M} (b : Y ⟶ B) (c : Y ⟶ C) (χ : b ≫ f ⟶ c ≫ g),
      ∃ a : Y ⟶ P, a ≫ q = b ∧ a ≫ p = c ∧ Arrow.mk (a ◁ φ) = Arrow.mk χ)
    (full : ∀ {Y : M} (x y : Y ⟶ P) (u : x ≫ q ⟶ y ≫ q) (v : x ≫ p ⟶ y ≫ p),
      paste φ x ≫ v ▷ g = u ▷ f ≫ paste φ y →
      ∃ τ : x ⟶ y, τ ▷ q = u ∧ τ ▷ p = v)
    (surj : ∀ (X : M) (c : X ⟶ C) (b : X ⟶ B),
      Function.Surjective (rightFactor (RightLift.mk i ε) c b))
    (endo : ∀ (X : M) (c : X ⟶ C) (τ : c ≫ i ⟶ c ≫ i),
      rightFactor (RightLift.mk i ε) c (c ≫ i) τ = ((RightLift.mk i ε).whisker c).counit →
      IsIso τ) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk i ε)) := by
  obtain ⟨δ, hδ⟩ := surj _ p q φ
  apply (isAbsKan_iff_bijective_rightFactor _).mpr
  intro X c b
  refine ⟨?_, surj X c b⟩
  intro α β h
  let χ := rightFactor (RightLift.mk i ε) c b α
  let χ' := ((RightLift.mk i ε).whisker c).counit
  obtain ⟨x, l, r, e⟩ := one b c χ
  obtain ⟨y, l', r', e'⟩ := one (c ≫ i) c χ'
  have : IsIso (component δ y l' r') :=
    endo X c _ (component_factor φ δ hδ y l' r' χ' e')
  have key (s : b ⟶ c ≫ i) (hs : χ = rightFactor (RightLift.mk i ε) c b s) :
      component δ x l r ≫ (𝟙 c) ▷ i = s ≫ component δ y l' r' :=
    natural φ δ x y l r l' r' χ χ' e e' s (𝟙 c)
      (by rw [id_whiskerRight, Category.comp_id]; exact hs) (full x y)
  exact (cancel_mono (component δ y l' r')).mp ((key α rfl).symm.trans (key β h))

end Pasting

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    {A B C X : D} (f : B ⟶ A) (g : C ⟶ A)

include K in
private theorem upgrade {i : of C ⟶ of B} {ε : i ≫ ofHom f ⟶ ofHom g}
    (surj : ∀ (X : HomotopyTwoCategory D) (c : X ⟶ of C) (b : X ⟶ of B),
      Function.Surjective (rightFactor (RightLift.mk i ε) c b))
    (endo : ∀ (X : HomotopyTwoCategory D) (c : X ⟶ of C) (τ : c ≫ i ⟶ c ≫ i),
      rightFactor (RightLift.mk i ε) c (c ≫ i) τ = ((RightLift.mk i ε).whisker c).counit →
      IsIso τ) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk i ε)) := by
  apply upgrade_aux (q := ofHom (commaP0 K f g)) (p := ofHom (commaP1 K f g))
    (commaCell K f g) (fun {Y} ↦ comma_oneCellInduction K f g (X := Y)) _ surj endo
  intro Y x y u v w
  exact comma_twoCellInduction K f g (X := Y) (a := x) (a' := y) u v
    (square (x := x) (y := y) (q := ofHom (commaP0 K f g))
      (p := ofHom (commaP1 K f g)) (f := ofHom f) (g := ofHom g) (commaCell K f g) u v w)

section Projection

variable {M : Type*} [Bicategory M] {A B C P X : M} {f : B ⟶ A} {g : C ⟶ A}
    {q : P ⟶ B} {p : P ⟶ A} (φ : q ≫ f ⟶ p ≫ 𝟙 A)

private def leg (x : X ⟶ P) : (x ≫ q) ≫ f ⟶ x ≫ p :=
  paste φ x ≫ (ρ_ (x ≫ p)).hom

private theorem leg_nat {x y : X ⟶ P} (τ : x ⟶ y) :
    leg φ x ≫ τ ▷ p = (τ ▷ q) ▷ f ≫ leg φ y := by
  unfold leg paste
  calc
    _ = (α_ x q f).hom ≫ (x ◁ φ ≫ τ ▷ (p ≫ 𝟙 A)) ≫
      (α_ y p (𝟙 A)).inv ≫ (ρ_ (y ≫ p)).hom := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

private theorem leg_square {x y : X ⟶ P} (l : x ≫ q ⟶ y ≫ q) (r : x ≫ p ⟶ y ≫ p)
    (h : leg φ x ≫ r = l ▷ f ≫ leg φ y) :
    paste φ x ≫ r ▷ 𝟙 A = l ▷ f ≫ paste φ y := by
  apply (cancel_mono (ρ_ (y ≫ p)).hom).mp
  simpa only [leg, Category.assoc, rightUnitor_naturality] using h

private theorem leg_name [Strict M] (x : X ⟶ P)
    (χ : (x ≫ q) ≫ f ⟶ x ≫ p)
    (e : Arrow.mk (x ◁ φ) = Arrow.mk (χ ≫ (ρ_ (x ≫ p)).inv)) :
    leg φ x = χ := by
  simp only [leg, paste_eq φ x _ e, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {i : C ⟶ P} (ε : i ≫ p ⟶ g)

private def down : (i ≫ q) ≫ f ⟶ g := leg φ i ≫ ε

private def proj (c : X ⟶ C) : (c ≫ i) ≫ p ⟶ c ≫ g :=
  (α_ c i p).hom ≫ c ◁ ε

private theorem factor (c : X ⟶ C) {b : X ⟶ B} (l : b ⟶ (c ≫ i) ≫ q) :
    rightFactor (RightLift.mk (i ≫ q) (down φ ε)) c b (l ≫ (α_ c i q).hom) =
      l ▷ f ≫ leg φ (c ≫ i) ≫ proj ε c := by
  rw [rightFactor, RightLift.whisker_counit]
  change (l ≫ (α_ c i q).hom) ▷ f ≫ (α_ c (i ≫ q) f).hom ≫ c ◁ down φ ε = _
  unfold down leg paste proj
  bicategory

private theorem invert (H : RightLift.IsKan (RightLift.mk i ε)) {y : C ⟶ P}
    (τ : i ⟶ y) (w : y ≫ p = g) (e : τ ▷ p ≫ eqToHom w = ε) : IsIso ε := by
  let s := RightLift.mk y (eqToHom w)
  let σ : y ⟶ i := H.desc s
  have h : σ ▷ p ≫ ε = eqToHom w := H.fac s
  have hh : τ ≫ σ = 𝟙 i := by
    apply H.hom_ext
    change (τ ≫ σ) ▷ p ≫ ε = 𝟙 i ▷ p ≫ ε
    rw [comp_whiskerRight, Category.assoc, h, e, id_whiskerRight, Category.id_comp]
  refine ⟨eqToHom w.symm ≫ σ ▷ p, ?_, ?_⟩
  · rw [← e, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← comp_whiskerRight, hh, id_whiskerRight]
  · rw [Category.assoc, h, eqToHom_trans, eqToHom_refl]
-- Name the composite with ε. The induced map to that name has projection ε.
private theorem invert_aux
    (one : ∀ {Y : M} (b : Y ⟶ B) (a : Y ⟶ A) (χ : b ≫ f ⟶ a),
    ∃ x : Y ⟶ P, ∃ (l : x ≫ q = b) (r : x ≫ p = a),
      leg φ x ≫ eqToHom r = eqToHom l ▷ f ≫ χ)
    (full : ∀ {Y : M} (x y : Y ⟶ P) (l : x ≫ q ⟶ y ≫ q) (r : x ≫ p ⟶ y ≫ p),
      leg φ x ≫ r = l ▷ f ≫ leg φ y → ∃ τ : x ⟶ y, τ ▷ q = l ∧ τ ▷ p = r)
    (H : RightLift.IsKan (RightLift.mk i ε)) : IsIso ε := by
  obtain ⟨y, l, r, e⟩ := one (i ≫ q) g (down φ ε)
  obtain ⟨τ, _, h⟩ := full i y (eqToHom l.symm) (ε ≫ eqToHom r.symm) (by
    apply (cancel_mono (eqToHom r)).mp
    simp only [Category.assoc, e, down, eqToHom_trans, eqToHom_refl, Category.comp_id,
      ← comp_whiskerRight_assoc, id_whiskerRight, Category.id_comp])
  apply invert ε H τ r
  rw [h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem proj_iso [IsIso ε] (c : X ⟶ C) : IsIso (proj ε c) := by
  unfold proj
  infer_instance

attribute [local instance] proj_iso

private theorem factor' (c : X ⟶ C) {b : X ⟶ B} (l : b ⟶ c ≫ i ≫ q) :
    rightFactor (RightLift.mk (i ≫ q) (down φ ε)) c b l =
      (l ≫ (α_ c i q).inv) ▷ f ≫ leg φ (c ≫ i) ≫ proj ε c := by
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    factor φ ε c (l ≫ (α_ c i q).inv)

private theorem surj [IsIso ε]
    (full : ∀ {Y : M} (x y : Y ⟶ P) (l : x ≫ q ⟶ y ≫ q) (r : x ≫ p ⟶ y ≫ p),
      leg φ x ≫ r = l ▷ f ≫ leg φ y → ∃ τ : x ⟶ y, τ ▷ q = l ∧ τ ▷ p = r)
    (H : RightLift.IsAbsKan (RightLift.mk (i ≫ q) (down φ ε)))
    (c : X ⟶ C) (x : X ⟶ P) :
    Function.Surjective (rightFactor (RightLift.mk i ε) c x) := by
  intro χ
  obtain ⟨l, hl⟩ :=
    ((isAbsKan_iff_bijective_rightFactor _).mp ⟨H⟩ X c (x ≫ q)).2 (leg φ x ≫ χ)
  rw [factor'] at hl
  obtain ⟨τ, _, ht⟩ := full x (c ≫ i) (l ≫ (α_ c i q).inv) (χ ≫ inv (proj ε c)) (by
    apply (cancel_mono (proj ε c)).mp
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, hl])
  refine ⟨τ, ?_⟩
  change τ ▷ p ≫ proj ε c = χ
  rw [ht, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem endo [IsIso ε] (H : RightLift.IsAbsKan (RightLift.mk (i ≫ q) (down φ ε)))
    (c : X ⟶ C) (τ : c ≫ i ⟶ c ≫ i)
    (e : rightFactor (RightLift.mk i ε) c (c ≫ i) τ = ((RightLift.mk i ε).whisker c).counit) :
    τ ▷ q = 𝟙 _ ∧ τ ▷ p = 𝟙 _ := by
  have hp : τ ▷ p = 𝟙 _ := by
    apply (cancel_mono (proj ε c)).mp
    rw [Category.id_comp]
    exact e
  refine ⟨?_, hp⟩
  apply (cancel_mono (α_ c i q).hom).mp
  apply ((isAbsKan_iff_bijective_rightFactor _).mp ⟨H⟩ X c ((c ≫ i) ≫ q)).1
  rw [factor, factor, ← Category.assoc ((τ ▷ q) ▷ f), ← leg_nat, hp, Category.comp_id,
    id_whiskerRight, Category.id_comp]

-- Test on the name of the identity of b ≫ f to recover uniqueness downstairs.
private theorem recover [IsIso ε]
    (one : ∀ {Y : M} (b : Y ⟶ B) (a : Y ⟶ A) (χ : b ≫ f ⟶ a),
    ∃ x : Y ⟶ P, ∃ (l : x ≫ q = b) (r : x ≫ p = a),
      leg φ x ≫ eqToHom r = eqToHom l ▷ f ≫ χ)
    (full : ∀ {Y : M} (x y : Y ⟶ P) (l : x ≫ q ⟶ y ≫ q) (r : x ≫ p ⟶ y ≫ p),
      leg φ x ≫ r = l ▷ f ≫ leg φ y → ∃ τ : x ⟶ y, τ ▷ q = l ∧ τ ▷ p = r)
    (H : RightLift.IsAbsKan (RightLift.mk i ε)) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (i ≫ q) (down φ ε))) := by
  apply (isAbsKan_iff_bijective_rightFactor _).mpr
  intro Y c b
  obtain ⟨x, rfl, r, e⟩ := one b (b ≫ f) (𝟙 _)
  simp only [eqToHom_refl, id_whiskerRight, Category.comp_id] at e
  have h : IsIso (leg φ x) := by
    have hh : leg φ x = eqToHom r.symm := by
      apply (cancel_mono (eqToHom r)).mp
      rw [e, eqToHom_trans, eqToHom_refl]
    rw [hh]
    infer_instance
  refine (Function.bijective_iff_existsUnique _).mpr fun χ ↦ ?_
  obtain ⟨τ, hτ, u⟩ := ((isAbsKan_iff_bijective_rightFactor _).mp ⟨H⟩ Y c x).existsUnique
    (inv (leg φ x) ≫ χ)
  change x ⟶ c ≫ i at τ
  change τ ▷ p ≫ proj ε c = _ at hτ
  refine ⟨τ ▷ q ≫ (α_ c i q).hom, ?_, ?_⟩
  · dsimp only
    rw [factor, ← Category.assoc, ← leg_nat φ τ, Category.assoc, hτ, IsIso.hom_inv_id_assoc]
  · intro l hl
    rw [factor'] at hl
    obtain ⟨σ, hq, hp⟩ := full x (c ≫ i) (l ≫ (α_ c i q).inv) (τ ▷ p) (by
      apply (cancel_mono (proj ε c)).mp
      rw [Category.assoc, hτ, IsIso.hom_inv_id_assoc, Category.assoc, hl])
    have he : σ = τ := u σ (by
      change σ ▷ p ≫ proj ε c = _
      rw [hp, hτ])
    rw [← he, hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Projection

local notation "P" => of (comma K f (𝟙 A))
local notation "p₀" => ofHom (commaP0 K f (𝟙 A))
local notation "p₁" => ofHom (commaP1 K f (𝟙 A))
local notation "φ" => commaCell K f (𝟙 A)

private theorem name {Y : HomotopyTwoCategory D} (b : Y ⟶ of B) (a : Y ⟶ of A)
    (χ : b ≫ ofHom f ⟶ a) :
    ∃ x : Y ⟶ P, ∃ (l : x ≫ p₀ = b) (r : x ≫ p₁ = a),
      leg (q := p₀) (p := p₁) (f := ofHom f) φ x ≫ eqToHom r = eqToHom l ▷ ofHom f ≫ χ := by
  obtain ⟨x, rfl, rfl, e⟩ :=
    comma_oneCellInduction K f (𝟙 A) (X := Y) b a (χ ≫ (ρ_ a).inv)
  rw [← leg_name (q := p₀) (p := p₁) (f := ofHom f) φ x χ e]
  exact ⟨x, rfl, rfl, by
    simp only [eqToHom_refl, id_whiskerRight, Category.comp_id, Category.id_comp]⟩

private theorem lift {Y : HomotopyTwoCategory D} (x y : Y ⟶ P)
    (l : x ≫ p₀ ⟶ y ≫ p₀) (r : x ≫ p₁ ⟶ y ≫ p₁)
    (e : leg (q := p₀) (p := p₁) (f := ofHom f) φ x ≫ r =
      l ▷ ofHom f ≫ leg (q := p₀) (p := p₁) (f := ofHom f) φ y) :
    ∃ τ : x ⟶ y, τ ▷ p₀ = l ∧ τ ▷ p₁ = r :=
  comma_twoCellInduction K f (𝟙 A) (X := Y) (a := x) (a' := y) l r
    (square (x := x) (y := y) (q := p₀) (p := p₁) (f := ofHom f) φ l r
      (leg_square (x := x) (y := y) (q := p₀) (p := p₁) (f := ofHom f) φ l r e))

/-- Every lifting cell through the codomain projection is invertible
as soon as it is universal, even before testing change of parameter. -/
theorem isIso {i : of C ⟶ P} {ε : i ≫ p₁ ⟶ ofHom g}
    (H : RightLift.IsKan (RightLift.mk i ε)) : IsIso ε :=
  invert_aux (q := p₀) (p := p₁) (f := ofHom f) φ ε
    (fun {_} ↦ name K f) (fun {_} ↦ lift K f) H

/-- Project a given absolute lifting to the domain of f, pasting its own cell. -/
theorem project {i : of C ⟶ P} {ε : i ≫ p₁ ⟶ ofHom g}
    (H : RightLift.IsAbsKan (RightLift.mk i ε)) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (i ≫ p₀) (
      ((α_ i p₀ (ofHom f)).hom ≫ i ◁ φ ≫ (α_ i p₁ (𝟙 (of A))).inv) ≫
      (ρ_ (i ≫ p₁)).hom ≫ ε))) := by
  have := isIso K f g H.isKan
  rw [← Category.assoc _ (ρ_ (i ≫ p₁)).hom ε]
  exact recover (q := p₀) (p := p₁) (f := ofHom f) φ ε
    (fun {_} ↦ name K f) (fun {_} ↦ lift K f) H

private theorem promote {i : of C ⟶ P} {ε : i ≫ p₁ ⟶ ofHom g} [IsIso ε]
    (H : RightLift.IsAbsKan (RightLift.mk (i ≫ p₀)
      (down (q := p₀) (p := p₁) (f := ofHom f) φ ε))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk i ε)) := by
  apply upgrade K (commaP1 K f (𝟙 A)) g
  · exact fun _ c x ↦
      surj (q := p₀) (p := p₁) (f := ofHom f) φ ε (fun {_} ↦ lift K f) H c x
  · intro Y c τ e
    obtain ⟨h, k⟩ := endo (q := p₀) (p := p₁) (f := ofHom f) φ ε H c τ e
    exact comma_twoCellConservativity K f (𝟙 A) (X := Y)
      (a := c ≫ i) (a' := c ≫ i) τ (by rw [h]; infer_instance) (by rw [k]; infer_instance)

/-- Name any given lifting cell in the comma object. Its two projections
are exactly the old lift and the diagram, and the new cell is the identity
transported along the second projection equation. -/
theorem named {r : of C ⟶ of B} {ρ : r ≫ ofHom f ⟶ ofHom g}
    (H : RightLift.IsAbsKan (RightLift.mk r ρ)) :
    ∃ a : CommaMap K f (𝟙 A) r (ofHom g),
      commaPastedCell K f (𝟙 A) r (ofHom g) a = ρ ≫ (ρ_ (ofHom g)).inv ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk a.hom (eqToHom a.fac₁))) := by
  obtain ⟨x, rfl, e, h⟩ := name K f r (ofHom g) ρ
  simp only [eqToHom_refl, id_whiskerRight, Category.id_comp] at h
  refine ⟨⟨x, rfl, e⟩, ?_, ?_⟩
  · rw [← h]
    simp only [commaPastedCell, leg, paste, Strict.associator_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans]
    rfl
  · apply promote K f g (i := x) (ε := eqToHom e)
    unfold down
    rw [h]
    exact H

/-- Elements 3.6.14, existence on the two original cospans. -/
theorem exists_iff :
    (∃ (r : of C ⟶ of B) (ρ : r ≫ ofHom f ⟶ ofHom g),
      Nonempty (RightLift.IsAbsKan (RightLift.mk r ρ))) ↔
    ∃ (i : of C ⟶ P) (ε : i ≫ p₁ ⟶ ofHom g),
      Nonempty (RightLift.IsAbsKan (RightLift.mk i ε)) := by
  constructor
  · rintro ⟨r, ρ, ⟨H⟩⟩
    obtain ⟨a, _, h⟩ := named K f g H
    exact ⟨a.hom, _, h⟩
  · rintro ⟨i, ε, ⟨H⟩⟩
    exact ⟨_, _, project K f g H⟩

end

end LeanFormalizations.InfinityCosmos.CommaCodomainLifting
