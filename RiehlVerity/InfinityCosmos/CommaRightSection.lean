module

public import RiehlVerity.InfinityCosmos.RightRepresentationSection
public import RiehlVerity.InfinityCosmos.RightCommaClassification

/-!
# Right representations via a section of the codomain projection

[Elements Theorem 3.5.12, pp. 90–92](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=104)
and [Corollary 3.6.10, p. 96](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=110).

For an arbitrary invertible counit, transpose the identity at the second
leg of a test map into the comma object. Its first projection gives the
factorization. Any competing factorization lifts by weak two-cell
induction, and the adjunction forces the lifted cell to be the transpose.

Mathlib [whiskering and exchange](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean)
by Yuma Mizuno (copyright 2021),
[bicategorical adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno),
[transposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean)
by Yuma Mizuno and Joël Riou (copyright 2025 Yuma Mizuno),
[products by pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison), and
[arrow equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean)
by Markus Himmel (copyright 2020). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Enriched Limits Bicategory SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory AbsoluteLifting

noncomputable section

namespace CommaRightSection

section

variable {D : Type*} [Bicategory D] {A B C P X : D} {f : B ⟶ A} {g : C ⟶ A}
    {q : P ⟶ B} {p : P ⟶ C} {i : C ⟶ P} (φ : q ≫ f ⟶ p ≫ g)
    (a : Bicategory.Adjunction p i)

/-- The cell encoded by the right adjoint, normalized by its counit. -/
def cell : (i ≫ q) ≫ f ⟶ g :=
  (α_ i q f).hom ≫ i ◁ φ ≫ (α_ i p g).inv ≫ a.counit ▷ g ≫ (λ_ g).hom

private def δ (c : X ⟶ C) : (c ≫ i) ≫ p ⟶ c :=
  (α_ c i p).hom ≫ c ◁ a.counit ≫ (ρ_ c).hom

private def paste (x : X ⟶ P) : (x ≫ q) ≫ f ⟶ (x ≫ p) ≫ g :=
  (α_ x q f).hom ≫ x ◁ φ ≫ (α_ x p g).inv

private theorem paste_naturality {x y : X ⟶ P} (τ : x ⟶ y) :
    paste φ x ≫ (τ ▷ p) ▷ g = (τ ▷ q) ▷ f ≫ paste φ y := by
  unfold paste
  calc
    _ = (α_ x q f).hom ≫ (x ◁ φ ≫ τ ▷ (p ≫ g)) ≫ (α_ y p g).inv := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

private theorem factor (c : X ⟶ C) {b : X ⟶ B} (β : b ⟶ c ≫ i ≫ q) :
    rightFactor (RightLift.mk (i ≫ q) (cell φ a)) c b β =
      (β ≫ (α_ c i q).inv) ▷ f ≫ paste φ (c ≫ i) ≫ δ a c ▷ g := by
  rw [rightFactor, RightLift.whisker_counit]
  change β ▷ f ≫ (α_ c (i ≫ q) f).hom ≫ c ◁ cell φ a = _
  unfold cell paste δ
  bicategory

private theorem proj [IsIso a.counit] (c : X ⟶ C) : IsIso (δ a c) := by
  unfold δ
  infer_instance

attribute [local instance] proj

private theorem over [IsIso a.counit] (x : X ⟶ P) :
    ∃! τ : x ⟶ (x ≫ p) ≫ i, τ ▷ p = inv (δ a (x ≫ p)) := by
  let E : (x ≫ p ⟶ x ≫ p) ≃ (x ⟶ (x ≫ p) ≫ i) := a.homEquiv₂
  have he (τ : x ⟶ (x ≫ p) ≫ i) : E.symm τ = τ ▷ p ≫ δ a (x ≫ p) := rfl
  refine ⟨E (𝟙 _), ?_, fun τ h ↦ E.symm_apply_eq.mp ?_⟩
  · apply (cancel_mono (δ a (x ≫ p))).mp
    rw [← he, Equiv.symm_apply_apply, IsIso.inv_hom_id]
  · rw [he, h, IsIso.inv_hom_id]

private theorem induction_square {x y : X ⟶ P} (l : x ≫ q ⟶ y ≫ q) (r : x ≫ p ⟶ y ≫ p)
    (h : paste φ x ≫ r ▷ g = l ▷ f ≫ paste φ y) :
    (x ◁ φ) ≫ ((α_ x p g).inv ≫ (r ▷ g) ≫ (α_ y p g).hom) =
      ((α_ x q f).inv ≫ (l ▷ f) ≫ (α_ y q f).hom) ≫ (y ◁ φ) := by
  apply (cancel_epi (α_ x q f).hom).mp
  apply (cancel_mono (α_ y p g).inv).mp
  simpa only [paste, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h

private theorem unique_factor [IsIso a.counit] (x : X ⟶ P)
    (lift : ∀ (l : x ≫ q ⟶ ((x ≫ p) ≫ i) ≫ q) (r : x ≫ p ⟶ ((x ≫ p) ≫ i) ≫ p),
      paste φ x ≫ r ▷ g = l ▷ f ≫ paste φ ((x ≫ p) ≫ i) →
      ∃ τ : x ⟶ (x ≫ p) ≫ i, τ ▷ q = l ∧ τ ▷ p = r) :
    ∃! β, rightFactor (RightLift.mk (i ≫ q) (cell φ a)) (x ≫ p) (x ≫ q) β = paste φ x := by
  obtain ⟨τ, e, u⟩ := over a x
  refine ⟨τ ▷ q ≫ (α_ (x ≫ p) i q).hom, ?_, ?_⟩
  · dsimp only
    rw [factor, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc,
      ← paste_naturality, Category.assoc, e, ← comp_whiskerRight, IsIso.inv_hom_id,
      id_whiskerRight, Category.comp_id]
  · intro β h
    rw [factor] at h
    obtain ⟨σ, hq, hp⟩ := lift (β ≫ (α_ (x ≫ p) i q).inv) (inv (δ a (x ≫ p))) (by
      rw [← h, Category.assoc, Category.assoc, ← comp_whiskerRight,
        IsIso.hom_inv_id, id_whiskerRight, Category.comp_id])
    rw [← u σ hp, hq, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem paste_eq [Bicategory.Strict D] (x : X ⟶ P)
    (χ : (x ≫ q) ≫ f ⟶ (x ≫ p) ≫ g) (e : Arrow.mk (x ◁ φ) = Arrow.mk χ) :
    paste φ x = χ := by
  obtain ⟨l, r, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp e
  simp only [paste, h, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem test [Bicategory.Strict D] [IsIso a.counit] (b : X ⟶ B) (c : X ⟶ C)
    (χ : b ≫ f ⟶ c ≫ g)
    (w : ∃ x : X ⟶ P, x ≫ q = b ∧ x ≫ p = c ∧ Arrow.mk (x ◁ φ) = Arrow.mk χ)
    (lift : ∀ (x : X ⟶ P) (l : x ≫ q ⟶ ((x ≫ p) ≫ i) ≫ q) (r : x ≫ p ⟶ ((x ≫ p) ≫ i) ≫ p),
      paste φ x ≫ r ▷ g = l ▷ f ≫ paste φ ((x ≫ p) ≫ i) →
      ∃ τ : x ⟶ (x ≫ p) ≫ i, τ ▷ q = l ∧ τ ▷ p = r) :
    ∃! β, rightFactor (RightLift.mk (i ≫ q) (cell φ a)) c b β = χ := by
  obtain ⟨x, rfl, rfl, e⟩ := w
  rw [← paste_eq φ x χ e]
  exact unique_factor φ a x (lift x)

/-- With identity counit the formula recovers exactly the restricted comma cell. -/
theorem strict_cell [Bicategory.Strict D] (s : StrictRightAdjointRightInverse p) :
    Arrow.mk (cell φ s.adjunction) = Arrow.mk (s.right ◁ φ) := by
  simp only [cell, s.counit_eq, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, eqToHom_trans,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

end

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C : D}
    (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A)

local notation "P" => of (comma K f g)
local notation "p₀" => ofHom (commaP0 K f g)
local notation "p₁" => ofHom (commaP1 K f g)
local notation "φ" => commaCell K f g

/-- The actual right adjoint encodes an absolute lifting of g through f. -/
theorem absolute {i : of C ⟶ P} (a : p₁ ⊣ i) [IsIso a.counit] :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (i ≫ p₀) (cell φ a))) := by
  refine (isAbsKan_iff_bijective_rightFactor
    (RightLift.mk (i ≫ p₀) (cell φ a))).mpr fun X c b ↦ ?_
  refine (Function.bijective_iff_existsUnique _).mpr fun χ ↦ ?_
  exact test (q := p₀) (p := p₁) (f := ofHom f) (g := ofHom g) φ a b c χ
    (comma_oneCellInduction K f g (X := X) b c χ) fun x l r h ↦
      comma_twoCellInduction K f g (X := X) (a := x) (a' := (x ≫ p₁) ≫ i) l r
        (induction_square (q := p₀) (p := p₁) (f := ofHom f) (g := ofHom g)
          (x := x) (y := (x ≫ p₁) ≫ i) φ l r h)

theorem represents {i : of C ⟶ P} (a : p₁ ⊣ i) [IsIso a.counit] :
    CommaRightRepresentedBy K f g (i ≫ p₀) :=
  (commaRightRepresentedBy_iff_exists_isAbsKan K f g _).mpr
    ⟨cell φ a, absolute K f g a⟩


private theorem lift_components {L : Type*} [Category* L] {S T U V : L} [HasBinaryProduct U V]
    (k : S ⟶ T) (x : T ⟶ U) (y : T ⟶ V) (a : S ⟶ U) (b : S ⟶ V)
    (h : k ≫ prod.lift x y = prod.lift a b) : k ≫ x = a ∧ k ≫ y = b := by
  constructor
  · simpa only [Category.assoc, prod.lift_fst] using congrArg (fun j ↦ j ≫ prod.fst) h
  · simpa only [Category.assoc, prod.lift_snd] using congrArg (fun j ↦ j ≫ prod.snd) h

private theorem comp_counit {L : Type*} [Bicategory L] {T U V : L}
    {l : T ⟶ U} {m : U ⟶ V} {u : U ⟶ T} {v : V ⟶ U}
    (a : l ⊣ u) (b : m ⊣ v) [IsIso a.counit] [IsIso b.counit] :
    IsIso (a.comp b).counit := by
  change IsIso (Bicategory.Adjunction.compCounit a b)
  unfold Bicategory.Adjunction.compCounit bicategoricalComp
  infer_instance

/-- Transport the identity section along the fibered equivalence. Its other
projection is the original representing functor, even before taking isomorphism classes. -/
theorem of_representation (r : C ⟶ B) (H : CommaRightRepresentedBy K f g r) :
    ∃ (i : of C ⟶ P) (a : p₁ ⊣ i), IsIso a.counit ∧ i ≫ p₀ = ofHom r := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨e⟩ := H
  let d : Bicategory.Equivalence P (of (comma K (𝟙 B) r)) := mapEquivalence (forgetSlice K (C ⨯ B))
    (mapEquivalence (Slice.comparisonTwoFunctor K (C ⨯ B)) e)
  obtain ⟨s, _, _, hs, _⟩ := exists_rightRepresentationFiberedAdjunction K r
  have w : d.hom ≫ ofHom (commaP1 K (𝟙 B) r) = p₁ := by
    have t : e.hom.left ≫ commaProjection K (𝟙 B) r = commaProjection K f g :=
      Slice.triangle e.hom
    rw [commaProjection_eq_prod_lift, commaProjection_eq_prod_lift] at t
    exact (lift_components _ _ _ _ _ t).1
  have w₀ : d.inv ≫ p₀ = ofHom (commaP0 K (𝟙 B) r) := by
    have t : e.inv.left ≫ commaProjection K f g = commaProjection K (𝟙 B) r :=
      Slice.triangle e.inv
    rw [commaProjection_eq_prod_lift, commaProjection_eq_prod_lift] at t
    exact (lift_components _ _ _ _ _ t).2
  have : IsIso d.adj.counit := d.counit.isIso_hom
  have : IsIso s.adjunction.counit := by rw [s.counit_eq]; infer_instance
  rw [← w]
  refine ⟨_, d.adj.comp s.adjunction, comp_counit d.adj s.adjunction, ?_⟩
  erw [Strict.assoc, w₀, hs]

/-- Theorem 3.5.12 for the actual codomain projection. -/
theorem representable_iff :
    CommaRightRepresentable K f g ↔ HasRightAdjointRightInverse p₁ := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨i, a, ha, -⟩ := of_representation K f g r h
    exact ⟨i, a, ha⟩
  · rintro ⟨i, a, ha⟩
    exact ⟨_, represents K f g a⟩

theorem isofibration_p₁ : K.isofibrations (commaP1 K f g) := by
  let : HasConicalTerminal SSet.{v} D := K.terminal
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  have h : K.isofibrations (prod.fst : C ⨯ B ⟶ C) :=
    K.isofibration_of_isPullback (IsPullback.of_hasBinaryProduct' C B).flip
      (K.isofibration_to_terminal terminalIsTerminal (terminal.from B))
  have hp := K.isofibration_comp (isofibration_commaProjection K f g) h
  rw [commaProjection_eq_prod_lift, prod.lift_fst] at hp
  exact hp

/-- The comma object over the parameter of the second leg. -/
abbrev commaOver : K.Slice C :=
  Slice.mk (commaP1 K f g) (isofibration_p₁ K f g)

/-- Corollary 3.6.10, using terminality in the enriched slice. -/
theorem representable_iff_fiberedTerminal :
    CommaRightRepresentable K f g ↔ (commaOver K f g).HasFiberedTerminal :=
  (representable_iff K f g).trans (commaOver K f g).hasFiberedTerminal_iff.symm

/-- Keep the given terminal element, including its chosen adjunction. -/
@[expose] def ofFibered {r : of (Slice.identity K C) ⟶ of (commaOver K f g)}
    (b : ofHom (commaOver K f g).toIdentity ⊣ r) : StrictRightAdjointRightInverse p₁ where
  right := ofHom (show Slice.identity K C ⟶ commaOver K f g from r).left
  isSection := (commaOver K f g).isSection r
  adjunction := (commaOver K f g).ambientAdjunction b
  counit_eq := (commaOver K f g).ambientAdjunction_counit b

/-- The representing functor and the absolute lifting encoded by the
specified section, without replacing the adjunction. -/
theorem strict_absolute (s : StrictRightAdjointRightInverse p₁) :
    ∃ ρ : (s.right ≫ p₀) ≫ ofHom f ⟶ ofHom g,
      Arrow.mk ρ = Arrow.mk (s.right ◁ φ) ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk (s.right ≫ p₀) ρ)) := by
  have : IsIso s.adjunction.counit := by rw [s.counit_eq]; infer_instance
  exact ⟨_, strict_cell (q := p₀) (p := p₁) (f := ofHom f) (g := ofHom g) φ s,
    absolute K f g s.adjunction⟩

end CommaRightSection

end

end LeanFormalizations.InfinityCosmos
