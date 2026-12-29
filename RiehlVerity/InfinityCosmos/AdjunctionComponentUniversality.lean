module

public import RiehlVerity.InfinityCosmos.CommaWeakUniversalProperty
public import RiehlVerity.InfinityCosmos.DiagramLimits
import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryProducts
import RiehlVerity.InfinityCosmos.MinimalAdjunction

/-!
# Universal unit and counit components

[Elements, Proposition 4.1.5](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=117), printed p. 103.
At a point, any representative in the comma object of the given absolute
right lift is terminal. The dual assertion holds for absolute left lifts.
We use the specified adjunction's restricted counit and unit for these lifts.
Equality in the arrow category compares the actual whiskered cells with
their components including the endpoint identifications.

The weak comma universal property supplies existence. Its conservativity
on the two legs makes the triangle composites invertible. Lemma 2.1.11
then gives the required adjunctions with the terminal projection.
The proof never assumes that the projections are jointly faithful.

The calculation uses Mathlib's
[interchange law and associators](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L103-L117)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strict bicategories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno) and
[adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L70-L105)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.AdjunctionComponentUniversality

open HomotopyTwoCategory AbsoluteLifting

noncomputable section

section Pasting

variable {L : Type u} [Bicategory.{w,v} L] [Strict L]
    {P X T A B C : L} {f : B ⟶ A} {g : C ⟶ A} {p : P ⟶ B} {q : P ⟶ C}

/-- The comma cell on a generalized element, reassociated onto its two legs. -/
def cell (φ : p ≫ f ⟶ q ≫ g) (x : X ⟶ P) :
    (x ≫ p) ≫ f ⟶ (x ≫ q) ≫ g :=
  (α_ x p f).hom ≫ x ◁ φ ≫ (α_ x q g).inv

private theorem square (φ : p ≫ f ⟶ q ≫ g) {x y : X ⟶ P} (m : x ≫ p ⟶ y ≫ p)
    (n : x ≫ q ⟶ y ≫ q)
    (h : cell φ x ≫ (n ▷ g) = (m ▷ f) ≫ cell φ y) :
    x ◁ φ ≫ ((α_ x q g).inv ≫ (n ▷ g) ≫ (α_ y q g).hom) =
      ((α_ x p f).inv ≫ (m ▷ f) ≫ (α_ y p f).hom) ≫ y ◁ φ := by
  rw [← cancel_epi (α_ x p f).hom, ← cancel_mono (α_ y q g).inv]
  simpa only [cell, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    Category.comp_id] using h

private theorem cell_natural (φ : p ≫ f ⟶ q ≫ g) {x y : X ⟶ P} (τ : x ⟶ y) :
    cell φ x ≫ (τ ▷ q) ▷ g = (τ ▷ p) ▷ f ≫ cell φ y := by
  simp only [cell, Category.assoc, Iso.inv_hom_id_assoc,
    ← whisker_exchange_assoc, whiskerRight_comp_symm]

private theorem cell_mk (φ : p ≫ f ⟶ q ≫ g) (x : X ⟶ P) :
    Arrow.mk (cell φ x) = Arrow.mk (x ◁ φ) := by
  simp only [cell, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

private theorem cell_pre (φ : p ≫ f ⟶ q ≫ g) (z : T ⟶ P) (h : X ⟶ T)
    {x y : T ⟶ A} {α : x ⟶ y} (hz : Arrow.mk (z ◁ φ) = Arrow.mk α) :
    Arrow.mk (cell φ (h ≫ z)) = Arrow.mk (h ◁ α) := by
  rw [cell_mk, comp_whiskerLeft]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  exact congrArg (fun t : Arrow (T ⟶ A) ↦ Arrow.mk (h ◁ t.hom)) hz


private theorem right_bijective {a : T ⟶ A} {r : T ⟶ B}
    (ρ : r ≫ f ⟶ a) (hr : (RightLift.mk r ρ).IsAbsKan)
    (h : X ⟶ T) (k : X ⟶ B) {r' : X ⟶ B} {a' : X ⟶ A}
    (w : r' ≫ f ⟶ a') (er : r' = h ≫ r)
    (hw : Arrow.mk w = Arrow.mk (h ◁ ρ)) :
    Function.Bijective (fun β : k ⟶ r' ↦ β ▷ f ≫ w) := by
  have ea : a' = h ≫ a := congrArg Arrow.right hw
  subst r' a'
  have e : w = ((RightLift.mk r ρ).whisker h).counit := by
    apply (Arrow.mk_inj _ _).mp
    simp only [RightLift.whisker_counit, Strict.associator_eqToIso, eqToIso.hom,
      Arrow.arrow_mk_eqToHom_comp, hw]
    rfl
  rw [e]
  exact (isAbsKan_iff_bijective_rightFactor _).mp ⟨hr⟩ X h k

private theorem left_bijective {a : T ⟶ A} {l : T ⟶ C}
    (η : a ⟶ l ≫ g) (hl : (LeftLift.mk l η).IsAbsKan)
    (h : X ⟶ T) (k : X ⟶ C) {l' : X ⟶ C} {a' : X ⟶ A}
    (w : a' ⟶ l' ≫ g) (el : l' = h ≫ l)
    (hw : Arrow.mk w = Arrow.mk (h ◁ η)) :
    Function.Bijective (fun β : l' ⟶ k ↦ w ≫ β ▷ g) := by
  have ea : a' = h ≫ a := congrArg Arrow.left hw
  subst l' a'
  have e : w = ((LeftLift.mk l η).whisker h).unit := by
    apply (Arrow.mk_inj _ _).mp
    simp only [LeftLift.whisker_unit, Strict.associator_eqToIso, eqToIso.inv,
      Arrow.arrow_mk_comp_eqToHom, hw]
    rfl
  rw [e]
  exact (isAbsKan_iff_bijective_leftFactor _).mp ⟨hl⟩ X h k

end Pasting

section Terminal

variable {M : Type u} [Category.{v} M] [SimplicialCategory M] {T Q : M}
    (K : InfinityCosmos M) (hT : IsTerminal T) (z : of T ⟶ of Q)

include K hT in
private theorem end_to_terminal {X : M} {p : of X ⟶ of T} (e : p ⟶ p) :
    e = 𝟙 p := by
  let := terminalTwoCellUnique K hT X p p
  exact Subsingleton.elim _ _

include K hT in
private theorem into_terminal {X : M} {p q : of X ⟶ of T} (e : p ⟶ q) :
    IsIso e := by
  let := terminalTwoCellUnique K hT X p q
  rw [Subsingleton.elim e (eqToHom (show p = q from hT.hom_ext p q))]
  infer_instance

private theorem invert {L : Type*} [Bicategory L] {A B : L} {i : A ⟶ B}
    (h : ∀ τ : 𝟙 A ≫ i ⟶ 𝟙 A ≫ i, IsIso τ)
    (τ : 𝟙 A ≫ i ⟶ i ≫ 𝟙 B) : IsIso τ := by
  have := h (τ ≫ (ρ_ i).hom ≫ (λ_ i).inv)
  exact IsIso.of_isIso_comp_right τ ((ρ_ i).hom ≫ (λ_ i).inv)

include K in
private theorem terminal_of (η : 𝟙 (of Q) ⟶ ofHom (hT.from Q) ≫ z)
    (h : ∀ τ : 𝟙 (of T) ≫ z ⟶ 𝟙 (of T) ≫ z, IsIso τ) :
    Nonempty (Bicategory.Adjunction (ofHom (hT.from Q)) z) := by
  let ε := eqToHom (show z ≫ ofHom (hT.from Q) = 𝟙 (of T) from hT.hom_ext _ _)
  refine (MinimalAdjunction.nonempty_adjunction_iff _ _).mpr ⟨η, ε, into_terminal K hT _, ?_⟩
  let j := (λ_ z) ≪≫ (ρ_ z).symm
  have := h (j.hom ≫ rightZigzag η ε)
  exact IsIso.of_isIso_comp_left j.hom _

include K in
private theorem initial_of (ε : ofHom (hT.from Q) ≫ z ⟶ 𝟙 (of Q))
    (h : ∀ τ : 𝟙 (of T) ≫ z ⟶ 𝟙 (of T) ≫ z, IsIso τ) :
    Nonempty (Bicategory.Adjunction z (ofHom (hT.from Q))) := by
  let η := eqToHom (show 𝟙 (of T) = z ≫ ofHom (hT.from Q) from hT.hom_ext _ _)
  exact (MinimalAdjunction.nonempty_adjunction_iff _ _).mpr
    ⟨η, ε, invert h _, into_terminal K hT _⟩

end Terminal

variable {M : Type u} [Category.{v} M] [SimplicialCategory M] {T A B : M}
    (K : InfinityCosmos M) (hT : IsTerminal T)

section Counit

variable (f : B ⟶ A) (a : T ⟶ A)

local notation "Q" => of (comma K f a)
local notation "F" => ofHom f
local notation "p" => ofHom (commaP0 K f a)
local notation "q" => ofHom (commaP1 K f a)
local notation "φ" => (commaCell K f a : (p ≫ F ⟶ q ≫ ofHom a))

/-- Every representative of an absolute right lift at a point is terminal. -/
theorem terminal_of_right_lift {r : of T ⟶ of B} (ρ : r ≫ F ⟶ ofHom a)
    (hr : (RightLift.mk r ρ).IsAbsKan) (z : of T ⟶ Q)
    (hp : z ≫ p = r) (hz : Arrow.mk (z ◁ φ) = Arrow.mk ρ) :
    Nonempty (Bicategory.Adjunction (ofHom (hT.from (comma K f a))) z) := by
  let paste {X : M} (x : of X ⟶ Q) :=
    cell («p» := p) («q» := q) (f := F) (g := ofHom a) φ x
  have H (X : M) (h : of X ⟶ of T) (k : of X ⟶ of B) :
      Function.Bijective (fun β : k ⟶ (h ≫ z) ≫ p ↦ β ▷ F ≫ paste (h ≫ z)) :=
    right_bijective (L := HomotopyTwoCategory M) (f := F) (a := ofHom a) (r := r)
      ρ hr h k (r' := (h ≫ z) ≫ p) (a' := ((h ≫ z) ≫ q) ≫ ofHom a) (paste (h ≫ z))
      ((Strict.assoc h z p).trans (congrArg (h ≫ ·) hp))
      (cell_pre («p» := p) («q» := q) (f := F) (g := ofHom a) φ z h (α := ρ) hz)
  let t := ofHom (hT.from (comma K f a))
  let n : 𝟙 Q ≫ q ⟶ (t ≫ z) ≫ q :=
    eqToHom (show 𝟙 Q ≫ q = (t ≫ z) ≫ q from hT.hom_ext _ _)
  obtain ⟨m, hm⟩ := (H _ t (𝟙 Q ≫ p)).2 (paste (𝟙 Q) ≫ n ▷ ofHom a)
  obtain ⟨η, _⟩ := comma_twoCellInduction K f a m n
    (square («p» := p) («q» := q) (f := F) (g := ofHom a) φ (x := 𝟙 Q) (y := t ≫ z) m n hm.symm)
  refine terminal_of K hT z η ?_
  intro τ
  have hn := end_to_terminal K hT (τ ▷ q)
  have he := cell_natural («p» := p) («q» := q) (f := F) (g := ofHom a) φ τ
  simp only [hn, id_whiskerRight, Category.comp_id] at he
  have hm' : τ ▷ p = 𝟙 _ := by
    apply (H T (𝟙 (of T)) _).1
    simp only [ id_whiskerRight, Category.id_comp]
    exact he.symm
  exact comma_twoCellConservativity K f a τ (by rw [hm']; infer_instance)
    (by rw [hn]; infer_instance)


variable {u : A ⟶ B} (adj : Bicategory.Adjunction (ofHom f) (ofHom u))

/-- The counit at a, with the right unitor removed. -/
def counitAt : (ofHom a ≫ ofHom u) ≫ F ⟶ ofHom a :=
  (α_ (ofHom a) (ofHom u) F).hom ≫ ofHom a ◁ adj.counit ≫ (ρ_ (ofHom a)).hom

/-- Elements 4.1.5, first half. A terminal point with the actual counit component. -/
theorem terminal_counit :
    ∃ z : of T ⟶ Q, z ≫ p = ofHom a ≫ ofHom u ∧ z ≫ q = 𝟙 (of T) ∧
      Arrow.mk (z ◁ φ) = Arrow.mk (counitAt f a adj) ∧
      Nonempty (Bicategory.Adjunction (ofHom (hT.from (comma K f a))) z) := by
  obtain ⟨z, hp, hq, hz⟩ := comma_oneCellInduction K f a (ofHom a ≫ ofHom u) (𝟙 (of T))
    (counitAt f a adj ≫ (λ_ (ofHom a)).inv)
  rw [Strict.leftUnitor_eqToIso, eqToIso.inv, Arrow.arrow_mk_comp_eqToHom] at hz
  exact ⟨z, hp, hq, hz, terminal_of_right_lift K hT f a (counitAt f a adj)
    (rightOfAdjunction adj (ofHom a)) z hp hz⟩

end Counit

section Unit

variable (u : A ⟶ B) (b : T ⟶ B)

local notation "Q" => of (comma K b u)
local notation "G" => ofHom u
local notation "p" => ofHom (commaP0 K b u)
local notation "q" => ofHom (commaP1 K b u)
local notation "φ" => (commaCell K b u : (p ≫ ofHom b ⟶ q ≫ G))

/-- Every representative of an absolute left lift at a point is initial. -/
theorem initial_of_left_lift {l : of T ⟶ of A} (η : ofHom b ⟶ l ≫ G)
    (hl : (LeftLift.mk l η).IsAbsKan) (z : of T ⟶ Q)
    (hq : z ≫ q = l) (hz : Arrow.mk (z ◁ φ) = Arrow.mk η) :
    Nonempty (Bicategory.Adjunction z (ofHom (hT.from (comma K b u)))) := by
  let paste {X : M} (x : of X ⟶ Q) :=
    cell («p» := p) («q» := q) (f := ofHom b) (g := G) φ x
  have H (X : M) (h : of X ⟶ of T) (k : of X ⟶ of A) :
      Function.Bijective (fun β : (h ≫ z) ≫ q ⟶ k ↦ paste (h ≫ z) ≫ β ▷ G) :=
    left_bijective (L := HomotopyTwoCategory M) (g := G) (a := ofHom b) (l := l)
      η hl h k (l' := (h ≫ z) ≫ q) (a' := ((h ≫ z) ≫ p) ≫ ofHom b) (paste (h ≫ z))
      ((Strict.assoc h z q).trans (congrArg (h ≫ ·) hq))
      (cell_pre («p» := p) («q» := q) (f := ofHom b) (g := G) φ z h (α := η) hz)
  let t := ofHom (hT.from (comma K b u))
  let m : (t ≫ z) ≫ p ⟶ 𝟙 Q ≫ p :=
    eqToHom (show (t ≫ z) ≫ p = 𝟙 Q ≫ p from hT.hom_ext _ _)
  obtain ⟨n, hn⟩ := (H _ t (𝟙 Q ≫ q)).2 (m ▷ ofHom b ≫ paste (𝟙 Q))
  obtain ⟨ε, _⟩ := comma_twoCellInduction K b u m n
    (square («p» := p) («q» := q) (f := ofHom b) (g := G) φ (x := t ≫ z) (y := 𝟙 Q) m n hn)
  refine initial_of K hT z ε ?_
  intro τ
  have hm := end_to_terminal K hT (τ ▷ p)
  have he := cell_natural («p» := p) («q» := q) (f := ofHom b) (g := G) φ τ
  simp only [hm, id_whiskerRight, Category.id_comp] at he
  have hn' : τ ▷ q = 𝟙 _ := by
    apply (H T (𝟙 (of T)) _).1
    simp only [id_whiskerRight, Category.comp_id]
    exact he
  exact comma_twoCellConservativity K b u τ (by rw [hm]; infer_instance)
    (by rw [hn']; infer_instance)

variable {f : B ⟶ A} (adj : Bicategory.Adjunction (ofHom f) (ofHom u))

/-- The unit at b, with the right unitor removed. -/
def unitAt : ofHom b ⟶ (ofHom b ≫ ofHom f) ≫ G :=
  (ρ_ (ofHom b)).inv ≫ ofHom b ◁ adj.unit ≫ (α_ (ofHom b) (ofHom f) G).inv

/-- Elements 4.1.5, second half. An initial point with the actual unit component. -/
theorem initial_unit :
    ∃ z : of T ⟶ Q, z ≫ p = 𝟙 (of T) ∧ z ≫ q = ofHom b ≫ ofHom f ∧
      Arrow.mk (z ◁ φ) = Arrow.mk (unitAt u b adj) ∧
      Nonempty (Bicategory.Adjunction z (ofHom (hT.from (comma K b u)))) := by
  obtain ⟨z, hp, hq, hz⟩ := comma_oneCellInduction K b u (𝟙 (of T)) (ofHom b ≫ ofHom f)
    ((λ_ (ofHom b)).hom ≫ unitAt u b adj)
  rw [Strict.leftUnitor_eqToIso, eqToIso.hom, Arrow.arrow_mk_eqToHom_comp] at hz
  exact ⟨z, hp, hq, hz, initial_of_left_lift K hT u b (unitAt u b adj)
    (leftOfAdjunction adj (ofHom b)) z hq hz⟩

end Unit

end

end LeanFormalizations.InfinityCosmos.AdjunctionComponentUniversality
