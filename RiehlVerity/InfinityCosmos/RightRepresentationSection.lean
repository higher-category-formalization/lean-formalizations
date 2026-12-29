module

public import RiehlVerity.InfinityCosmos.CommaRepresentation
public import RiehlVerity.InfinityCosmos.CommaWeakUniversalProperty
public import RiehlVerity.InfinityCosmos.FiberedTerminal

/-!
# The identity section of a right representation

[Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 3.5.9 and
Corollary 3.5.10, pp.87–88](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=101).

Use the identity cell to induce the section and lift the comma cell and
an identity simultaneously to form the unit. One triangle follows from
the second projection. The other is invertible by comma conservativity
and idempotent by the first triangle. Lifting the specified adjunction
keeps the chosen section fixed.

Mathlib [whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L81-L112)
by Yuma Mizuno (copyright 2021),
[triangle idempotence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L73-L90)
and the [cancellation argument](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L212-L217)
adapted to an invertible second triangle by the method of Yuma Mizuno
and Fernando Chu (copyright 2023 Yuma Mizuno),
[arrow equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L94-L143)
by Markus Himmel (copyright 2020), and
[product pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L55-L58)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Enriched Limits Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

noncomputable section

section Calculus

variable {L : Type*} [Bicategory L] {A B X : L}
  {p : X ⟶ A} {i : A ⟶ X}

private theorem right_triangle (η : 𝟙 X ⟶ p ≫ i) (ε : i ≫ p ⟶ 𝟙 A)
    (h : leftZigzag η ε = (λ_ p).hom ≫ (ρ_ p).inv) [IsIso (i ◁ η)] [IsIso ε] :
    rightZigzag η ε = (ρ_ i).hom ≫ (λ_ i).inv := by
  let : IsIso (rightZigzag η ε) := by
    unfold rightZigzag bicategoricalComp
    infer_instance
  rw [← cancel_epi (rightZigzag η ε ≫ (λ_ i).hom ≫ (ρ_ i).inv)]
  calc
    _ = rightZigzag η ε ⊗≫ rightZigzag η ε := by bicategory
    _ = rightZigzag η ε := rightZigzag_idempotent_of_left_triangle _ _ h
    _ = _ := by simp

variable [Bicategory.Strict L]

private theorem strict_section (h : i ≫ p = 𝟙 A)
    (η : 𝟙 X ⟶ p ≫ i) (e : 𝟙 X ≫ p = (p ≫ i) ≫ p)
    (hη : η ▷ p = eqToHom e) [IsIso (i ◁ η)] :
    ∃ a : p ⊣ i, a.unit = η ∧ a.counit = eqToHom h := by
  have ht : leftZigzag η (eqToHom h) = (λ_ p).hom ≫ (ρ_ p).inv := by
    simp [leftZigzag, bicategoricalComp, hη, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  exact ⟨⟨η, eqToHom h, ht, right_triangle η (eqToHom h) ht⟩, rfl, rfl⟩

private theorem unit_section (a : p ⊣ i) (h : i ≫ p = 𝟙 A) (hc : a.counit = eqToHom h) :
    i ◁ a.unit = eqToHom (show i ≫ 𝟙 X = i ≫ p ≫ i by
      rw [Strict.comp_id, ← Strict.assoc, h, Strict.id_comp]) := by
  have t := a.right_triangle
  simp [rightZigzag, bicategoricalComp, hc, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at t
  apply (cancel_mono (eqToHom (show i ≫ p ≫ i = 𝟙 A ≫ i by
    rw [← Strict.assoc, h]))).1
  simpa only [eqToHom_trans] using t

variable {q : X ⟶ B} {f : A ⟶ B}

private theorem identity_pasting (φ : q ≫ 𝟙 B ⟶ p ≫ f) (h : i ≫ p = 𝟙 A)
    (k : i ≫ q = f) (u : Arrow.mk (i ◁ φ) = Arrow.mk (𝟙 f)) :
    i ◁ φ = eqToHom (show i ≫ q ≫ 𝟙 B = i ≫ p ≫ f by
      rw [Strict.comp_id, k, ← Strict.assoc, h, Strict.id_comp]) := by
  obtain ⟨l, r, t⟩ := (Arrow.mk_eq_mk_iff _ _).mp u
  simp only [t, Category.id_comp, eqToHom_trans]

private theorem lift_square (φ : q ≫ 𝟙 B ⟶ p ≫ f) (h : i ≫ p = 𝟙 A)
    (k : i ≫ q = f) (u : Arrow.mk (i ◁ φ) = Arrow.mk (𝟙 f))
    (e : 𝟙 X ≫ p = (p ≫ i) ≫ p) (s : 𝟙 X ≫ q = q ≫ 𝟙 B) (t : p ≫ f = (p ≫ i) ≫ q) :
    (𝟙 X ◁ φ) ≫ ((α_ (𝟙 X) p f).inv ≫ (eqToHom e ▷ f) ≫ (α_ (p ≫ i) p f).hom) =
      ((α_ (𝟙 X) q (𝟙 B)).inv ≫ ((eqToHom s ≫ φ ≫ eqToHom t) ▷ 𝟙 B) ≫
        (α_ (p ≫ i) q (𝟙 B)).hom) ≫ ((p ≫ i) ◁ φ) := by
  rw [id_whiskerLeft, comp_whiskerLeft, identity_pasting φ h k u, whiskerRight_id]
  simp only [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

private theorem section_iso (φ : q ≫ 𝟙 B ⟶ p ≫ f) (h : i ≫ p = 𝟙 A)
    (k : i ≫ q = f) (u : Arrow.mk (i ◁ φ) = Arrow.mk (𝟙 f))
    (η : 𝟙 X ⟶ p ≫ i) (s : 𝟙 X ≫ q = q ≫ 𝟙 B) (t : p ≫ f = (p ≫ i) ≫ q)
    (hη : η ▷ q = eqToHom s ≫ φ ≫ eqToHom t) :
    IsIso ((i ◁ η) ▷ q) := by
  rw [whisker_assoc, hη, whiskerLeft_comp, whiskerLeft_comp, identity_pasting φ h k u]
  infer_instance

private theorem identity_arrow (g : A ⟶ B) :
    Arrow.mk ((ρ_ g).hom ≫ (λ_ g).inv) = Arrow.mk (𝟙 g) := by
  rw [Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp]
  have h := Arrow.arrow_mk_comp_eqToHom (𝟙 g) (Strict.id_comp g).symm
  rw [Category.id_comp (eqToHom (Strict.id_comp g).symm)] at h
  exact h

end Calculus

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
  (K : InfinityCosmos D) {A B : D} (f : A ⟶ B)

local notation "P" => of (comma K (𝟙 B) f)
local notation "p₀" => ofHom (commaP0 K (𝟙 B) f)
local notation "p₁" => ofHom (commaP1 K (𝟙 B) f)
local notation "φ" => commaCell K (𝟙 B) f

/-- The codomain leg of the right representation is an isofibration. -/
theorem isofibration_rightRepresentationP1 :
    K.isofibrations (commaP1 K (𝟙 B) f) := by
  let : HasConicalTerminal SSet.{v} D := K.terminal
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  have h : K.isofibrations (prod.fst : A ⨯ B ⟶ A) :=
    K.isofibration_of_isPullback (IsPullback.of_hasBinaryProduct' A B).flip
      (K.isofibration_to_terminal terminalIsTerminal (terminal.from B))
  have hp := K.isofibration_comp (isofibration_commaProjection K (𝟙 B) f) h
  rw [commaProjection_eq_prod_lift, prod.lift_fst] at hp
  exact hp

/-- The identity 2-cell defines a section with the two specified projections. -/
theorem exists_rightRepresentationIdentity :
    ∃ i : of A ⟶ P, i ≫ p₀ = ofHom f ∧ i ≫ p₁ = 𝟙 (of A) ∧
      Arrow.mk (i ◁ φ) = Arrow.mk (𝟙 (ofHom f)) := by
  obtain ⟨i, h₀, h₁, hi⟩ := comma_oneCellInduction K (𝟙 B) f (ofHom f) (𝟙 (of A))
    ((ρ_ (ofHom f)).hom ≫ (λ_ (ofHom f)).inv)
  exact ⟨i, h₀, h₁, hi.trans (identity_arrow (ofHom f))⟩

private theorem lift_unit (i : of A ⟶ P) (h₀ : i ≫ p₀ = ofHom f) (h₁ : i ≫ p₁ = 𝟙 (of A))
    (hi : Arrow.mk (i ◁ φ) = Arrow.mk (𝟙 (ofHom f))) :
    ∃ a : p₁ ⊣ i, a.counit = eqToHom h₁ ∧
      Arrow.mk (a.unit ▷ p₀) = Arrow.mk (rightRepresentationCell K f) := by
  have e : 𝟙 P ≫ p₁ = (p₁ ≫ i) ≫ p₁ := by
    rw [Strict.id_comp, Strict.assoc, h₁, Strict.comp_id]
  have s : 𝟙 P ≫ p₀ = p₀ ≫ 𝟙 (of B) := by rw [Strict.id_comp, Strict.comp_id]
  have t : p₁ ≫ ofHom f = (p₁ ≫ i) ≫ p₀ := by rw [Strict.assoc, h₀]
  obtain ⟨η, a, b⟩ := comma_twoCellInduction K (𝟙 B) f (a := 𝟙 P) (a' := p₁ ≫ i)
    (eqToHom s ≫ φ ≫ eqToHom t) (eqToHom e)
    (lift_square (p := p₁) (q := p₀) (i := i) (f := ofHom f) φ h₁ h₀ hi e s t)
  have : IsIso (i ◁ η) := comma_twoCellConservativity K (𝟙 B) f (i ◁ η)
    (section_iso (p := p₁) (q := p₀) (i := i) (f := ofHom f) φ h₁ h₀ hi η s t a)
    (by rw [whisker_assoc, b]; infer_instance)
  obtain ⟨d, hd, hc⟩ := strict_section h₁ η e b
  refine ⟨d, hc, ?_⟩
  erw [hd, a, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom,
    rightRepresentationCell, Strict.rightUnitor_eqToIso, eqToIso.inv, Arrow.arrow_mk_eqToHom_comp]

/-- Lift a strict right adjoint right inverse without replacing its chosen section.
The fibered counit is an identity and forgetting recovers the entire adjunction. -/
theorem Slice.exists_fiberedAdjunctionOfStrictSection {K : InfinityCosmos D}
    (p : K.Slice A) (s : StrictRightAdjointRightInverse (ofHom p.projection)) :
    ∃ (a : ofHom p.toIdentity ⊣ ofHom (p.ofSection s))
      (h : ofHom (p.ofSection s) ≫ ofHom p.toIdentity = 𝟙 (of (Slice.identity K A))),
      a.counit = eqToHom h ∧ p.ambientAdjunction a = s.adjunction := by
  let hp : isofibrationProperty K (ofHom p.projection) := p.prop
  let hi : isofibrationProperty K (𝟙 (of A)) := K.isofibration_of_isIso (𝟙 A)
  let h : ofHom (p.ofSection s) ≫ ofHom p.toIdentity = 𝟙 (of (Slice.identity K A)) :=
    p.ofSection_toIdentity s
  let a := StrictSlice.adjunction hp hi s
  obtain ⟨b, hb, hm⟩ := Slice.exists_fiberedAdjunctionWithCounit (f := p.toIdentity)
    (g := p.ofSection s) a (eqToHom h)
    ((eqToHom_map ((Slice.comparisonTwoFunctor K A).mapFunctor _ _) h).trans
      (StrictSlice.adjunction_counit hp hi s).symm)
  refine ⟨b, h, hb, ?_⟩
  exact (congrArg (forgetSlice K A).mapAdjunction hm).trans
    (StrictSlice.forget_adjunction hp hi s)

/-- The right representation as an object over the domain of f. -/
abbrev rightRepresentationOver : K.Slice A :=
  Slice.mk (commaP1 K (𝟙 B) f) (isofibration_rightRepresentationP1 K f)

/-- Elements 3.5.9. Every section induced by the identity has the specified
adjunction. The two legs of the unit are the identity and the representation
cell. Restricting the unit along the section also gives the identity. -/
theorem rightRepresentationAdjunction (i : of A ⟶ P)
    (h₀ : i ≫ p₀ = ofHom f) (h₁ : i ≫ p₁ = 𝟙 (of A))
    (hi : Arrow.mk (i ◁ φ) = Arrow.mk (𝟙 (ofHom f))) :
    ∃ a : p₁ ⊣ i, a.counit = eqToHom h₁ ∧
      i ◁ a.unit = eqToHom (show i ≫ 𝟙 P = i ≫ p₁ ≫ i by
        rw [Strict.comp_id, ← Strict.assoc, h₁, Strict.id_comp]) ∧
      a.unit ▷ p₁ = eqToHom (show 𝟙 P ≫ p₁ = (p₁ ≫ i) ≫ p₁ by
        rw [Strict.id_comp, Strict.assoc, h₁, Strict.comp_id]) ∧
      Arrow.mk (a.unit ▷ p₀) = Arrow.mk (rightRepresentationCell K f) := by
  obtain ⟨a, hc, hφ⟩ := lift_unit K f i h₀ h₁ hi
  let s : StrictRightAdjointRightInverse p₁ := ⟨i, h₁, a, hc⟩
  exact ⟨a, hc, unit_section a h₁ hc, s.unit_whiskerRight, hφ⟩

/-- The identity-induced section in the enriched slice. The last equality
ensures that the ambient unit still projects to the given comma cell. -/
theorem exists_rightRepresentationFiberedAdjunction :
    let p := rightRepresentationOver K f
    ∃ (s : StrictRightAdjointRightInverse p₁)
      (b : ofHom p.toIdentity ⊣ ofHom (p.ofSection s))
      (h : ofHom (p.ofSection s) ≫ ofHom p.toIdentity = 𝟙 (of (Slice.identity K A))),
      s.right ≫ p₀ = ofHom f ∧
      Arrow.mk (s.right ◁ rightRepresentationCell K f) = Arrow.mk (𝟙 (ofHom f)) ∧
      b.counit = eqToHom h ∧ p.ambientAdjunction b = s.adjunction ∧
      Arrow.mk (s.adjunction.unit ▷ p₀) = Arrow.mk (rightRepresentationCell K f) := by
  obtain ⟨i, h₀, h₁, hi⟩ := exists_rightRepresentationIdentity K f
  obtain ⟨a, hc, _, _, hu⟩ := rightRepresentationAdjunction K f i h₀ h₁ hi
  let s : StrictRightAdjointRightInverse p₁ := ⟨i, h₁, a, hc⟩
  obtain ⟨b, h, hb, he⟩ := (rightRepresentationOver K f).exists_fiberedAdjunctionOfStrictSection s
  refine ⟨s, b, h, h₀, ?_, hb, he, hu⟩
  change Arrow.mk (i ◁ rightRepresentationCell K f) = _
  erw [rightRepresentationCell, Strict.rightUnitor_eqToIso, eqToIso.inv,
    whiskerLeft_comp, whiskerLeft_eqToHom, Arrow.arrow_mk_eqToHom_comp]
  exact hi

/-- Elements 3.5.10. When A is terminal, the point corresponding to
the identity of f is a right adjoint to the unique map to A. -/
theorem exists_terminalIdentityOfRightRepresentation (hA : IsTerminal A) :
    ∃ i : of A ⟶ P, i ≫ p₀ = ofHom f ∧
      Arrow.mk (i ◁ rightRepresentationCell K f) = Arrow.mk (𝟙 (ofHom f)) ∧
      Nonempty (ofHom (hA.from (comma K (𝟙 B) f)) ⊣ i) := by
  obtain ⟨s, _, _, h₀, hi, _⟩ := exists_rightRepresentationFiberedAdjunction K f
  refine ⟨s.right, h₀, hi, ?_⟩
  rw [hA.hom_ext (hA.from _) (commaP1 K (𝟙 B) f)]
  exact ⟨s.adjunction⟩

end

end LeanFormalizations.InfinityCosmos
