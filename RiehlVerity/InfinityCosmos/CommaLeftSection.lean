module

public import RiehlVerity.InfinityCosmos.LeftCommaClassification
public import RiehlVerity.InfinityCosmos.FiberedInitial
public import RiehlVerity.InfinityCosmos.MinimalAdjunction

/-!
# Initial sections for left representations

[Elements 4.3.2–3, p. 109](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=123).
Dual of [3.5.12](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=104)
and [3.6.10](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=110).
Use the domain projection and the actual left adjoint. For a test
object of the comma category, transpose the identity of its domain.
Weak two-cell induction and transposition give uniqueness of the
factorization. Compare [the right criterion](https://github.com/higher-category-formalization/lean-formalizations/pull/1241).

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

namespace CommaLeftSection

section

variable {D : Type*} [Bicategory D] {A B C P X : D} {f : B ⟶ A} {g : C ⟶ A}
    {q : P ⟶ B} {p : P ⟶ C} {i : C ⟶ P} (φ : p ≫ g ⟶ q ≫ f)
    (a : Bicategory.Adjunction i p)

/-- The cocone encoded by the left adjoint and its unit. -/
def cell : g ⟶ (i ≫ q) ≫ f :=
  (λ_ g).inv ≫ a.unit ▷ g ≫ (α_ i p g).hom ≫ i ◁ φ ≫ (α_ i q f).inv

private def δ (c : X ⟶ C) : c ⟶ (c ≫ i) ≫ p :=
  (ρ_ c).inv ≫ c ◁ a.unit ≫ (α_ c i p).inv

private def paste (x : X ⟶ P) : (x ≫ p) ≫ g ⟶ (x ≫ q) ≫ f :=
  (α_ x p g).hom ≫ x ◁ φ ≫ (α_ x q f).inv

private theorem paste_naturality {x y : X ⟶ P} (τ : x ⟶ y) :
    paste φ x ≫ (τ ▷ q) ▷ f = (τ ▷ p) ▷ g ≫ paste φ y := by
  unfold paste
  calc
    _ = (α_ x p g).hom ≫ (x ◁ φ ≫ τ ▷ (q ≫ f)) ≫ (α_ y q f).inv := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

private theorem factor (c : X ⟶ C) {b : X ⟶ B} (β : c ≫ i ≫ q ⟶ b) :
    leftFactor (LeftLift.mk (i ≫ q) (cell φ a)) c b β =
      δ a c ▷ g ≫ paste φ (c ≫ i) ≫ ((α_ c i q).hom ≫ β) ▷ f := by
  rw [leftFactor, LeftLift.whisker_unit]
  change (c ◁ cell φ a ≫ (α_ c (i ≫ q) f).inv) ≫ β ▷ f = _
  unfold cell paste δ
  bicategory

private theorem proj [IsIso a.unit] (c : X ⟶ C) : IsIso (δ a c) := by
  unfold δ
  infer_instance

attribute [local instance] proj

private theorem over [IsIso a.unit] (x : X ⟶ P) :
    ∃! τ : (x ≫ p) ≫ i ⟶ x, τ ▷ p = inv (δ a (x ≫ p)) := by
  let E : ((x ≫ p) ≫ i ⟶ x) ≃ (x ≫ p ⟶ x ≫ p) := a.homEquiv₂
  have he (τ : (x ≫ p) ≫ i ⟶ x) : E τ = δ a (x ≫ p) ≫ τ ▷ p := by
    simp only [E, Bicategory.Adjunction.homEquiv₂, Equiv.coe_fn_mk, δ, Category.assoc]
  refine ⟨E.symm (𝟙 _), ?_, fun τ h ↦ E.eq_symm_apply.mpr ?_⟩
  · apply (cancel_epi (δ a (x ≫ p))).mp
    rw [← he, Equiv.apply_symm_apply, IsIso.hom_inv_id]
  · rw [he, h, IsIso.hom_inv_id]


private theorem induction_square {x y : X ⟶ P} (r : x ≫ p ⟶ y ≫ p) (l : x ≫ q ⟶ y ≫ q)
    (h : paste φ x ≫ l ▷ f = r ▷ g ≫ paste φ y) :
    (x ◁ φ) ≫ ((α_ x q f).inv ≫ (l ▷ f) ≫ (α_ y q f).hom) =
      ((α_ x p g).inv ≫ (r ▷ g) ≫ (α_ y p g).hom) ≫ (y ◁ φ) := by
  apply (cancel_epi (α_ x p g).hom).mp
  apply (cancel_mono (α_ y q f).inv).mp
  simpa only [paste, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h

private theorem unique_factor [IsIso a.unit] (x : X ⟶ P)
    (lift : ∀ (l : ((x ≫ p) ≫ i) ≫ p ⟶ x ≫ p) (r : ((x ≫ p) ≫ i) ≫ q ⟶ x ≫ q),
      paste φ ((x ≫ p) ≫ i) ≫ r ▷ f = l ▷ g ≫ paste φ x →
      ∃ τ : (x ≫ p) ≫ i ⟶ x, τ ▷ p = l ∧ τ ▷ q = r) :
    ∃! β, leftFactor (LeftLift.mk (i ≫ q) (cell φ a)) (x ≫ p) (x ≫ q) β = paste φ x := by
  obtain ⟨τ, e, u⟩ := over a x
  refine ⟨(α_ (x ≫ p) i q).inv ≫ τ ▷ q, ?_, ?_⟩
  · dsimp only
    rw [factor, Iso.hom_inv_id_assoc, paste_naturality, e, ← Category.assoc,
      ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]
  · intro β h
    rw [factor] at h
    obtain ⟨σ, hp, hq⟩ := lift (inv (δ a (x ≫ p))) ((α_ (x ≫ p) i q).hom ≫ β) (by
      rw [← h, ← Category.assoc, ← comp_whiskerRight,
        IsIso.inv_hom_id, id_whiskerRight, Category.id_comp])
    rw [← u σ hp, hq, Iso.inv_hom_id_assoc]

private theorem paste_eq [Bicategory.Strict D] (x : X ⟶ P)
    (χ : (x ≫ p) ≫ g ⟶ (x ≫ q) ≫ f) (e : Arrow.mk (x ◁ φ) = Arrow.mk χ) :
    paste φ x = χ := by
  obtain ⟨l, r, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp e
  simp only [paste, h, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem test [Bicategory.Strict D] [IsIso a.unit] (b : X ⟶ B) (c : X ⟶ C)
    (χ : c ≫ g ⟶ b ≫ f)
    (w : ∃ x : X ⟶ P, x ≫ p = c ∧ x ≫ q = b ∧ Arrow.mk (x ◁ φ) = Arrow.mk χ)
    (lift : ∀ (x : X ⟶ P) (l : ((x ≫ p) ≫ i) ≫ p ⟶ x ≫ p) (r : ((x ≫ p) ≫ i) ≫ q ⟶ x ≫ q),
      paste φ ((x ≫ p) ≫ i) ≫ r ▷ f = l ▷ g ≫ paste φ x →
      ∃ τ : (x ≫ p) ≫ i ⟶ x, τ ▷ p = l ∧ τ ▷ q = r) :
    ∃! β, leftFactor (LeftLift.mk (i ≫ q) (cell φ a)) c b β = χ := by
  obtain ⟨x, rfl, rfl, e⟩ := w
  rw [← paste_eq φ x χ e]
  exact unique_factor φ a x (lift x)

/-- With identity unit the formula recovers exactly the restricted comma cell. -/
theorem strict_cell [Bicategory.Strict D] (s : StrictLeftAdjointRightInverse p) :
    Arrow.mk (cell φ s.adjunction) = Arrow.mk (s.left ◁ φ) := by
  simp only [cell, s.unit_eq, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

end

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C : D}
    (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A)

local notation "P" => of (comma K g f)
local notation "p₁" => ofHom (commaP1 K g f)
local notation "p₀" => ofHom (commaP0 K g f)
local notation "φ" => commaCell K g f

/-- The actual left adjoint encodes an absolute lifting of g through f. -/
theorem absolute {i : of C ⟶ P} (a : i ⊣ p₀) [IsIso a.unit] :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk (i ≫ p₁) (cell φ a))) := by
  refine (isAbsKan_iff_bijective_leftFactor
    (LeftLift.mk (i ≫ p₁) (cell φ a))).mpr fun X c b ↦ ?_
  refine (Function.bijective_iff_existsUnique _).mpr fun χ ↦ ?_
  exact test (q := p₁) (p := p₀) (f := ofHom f) (g := ofHom g) φ a b c χ
    (comma_oneCellInduction K g f (X := X) c b χ) fun x l r h ↦
      comma_twoCellInduction K g f (X := X) (a := (x ≫ p₀) ≫ i) (a' := x) l r
        (induction_square (q := p₁) (p := p₀) (f := ofHom f) (g := ofHom g)
          (x := (x ≫ p₀) ≫ i) (y := x) φ l r h)

theorem represents {i : of C ⟶ P} (a : i ⊣ p₀) [IsIso a.unit] :
    CommaLeftRepresentedBy K g f (i ≫ p₁) :=
  (commaLeftRepresentedBy_iff_exists_isAbsKan K f g _).mpr
    ⟨cell φ a, absolute K f g a⟩


section Identity

variable {L : Type*} [Bicategory L] [Bicategory.Strict L] {U V W : L}
    {p : W ⟶ U} {q : W ⟶ V} {i : U ⟶ W} {r : U ⟶ V}
    (ψ : p ≫ r ⟶ q ≫ 𝟙 V) (h : i ≫ p = 𝟙 U)
    (k : i ≫ q = r) (u : Arrow.mk (i ◁ ψ) = Arrow.mk (𝟙 r))

include u in
private theorem identity_pasting :
    i ◁ ψ = eqToHom (show i ≫ p ≫ r = i ≫ q ≫ 𝟙 V by
      rw [Strict.comp_id, k, ← Strict.assoc, h, Strict.id_comp]) := by
  obtain ⟨l, t, w⟩ := (Arrow.mk_eq_mk_iff _ _).mp u
  simp only [w, Category.id_comp, eqToHom_trans]

include h k u in
private theorem lift_square (e : (p ≫ i) ≫ p = 𝟙 W ≫ p) (s : (p ≫ i) ≫ q = p ≫ r)
    (t : q ≫ 𝟙 V = 𝟙 W ≫ q) :
    ((p ≫ i) ◁ ψ) ≫ ((α_ (p ≫ i) q (𝟙 V)).inv ≫ ((eqToHom s ≫ ψ ≫ eqToHom t) ▷ 𝟙 V) ≫
        (α_ (𝟙 W) q (𝟙 V)).hom) =
      ((α_ (p ≫ i) p r).inv ≫ (eqToHom e ▷ r) ≫ (α_ (𝟙 W) p r).hom) ≫ (𝟙 W ◁ ψ) := by
  rw [id_whiskerLeft, comp_whiskerLeft, identity_pasting ψ h k u, whiskerRight_id]
  simp only [Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

include h k u in
private theorem section_iso (ε : p ≫ i ⟶ 𝟙 W) (s : (p ≫ i) ≫ q = p ≫ r)
    (t : q ≫ 𝟙 V = 𝟙 W ≫ q) (hε : ε ▷ q = eqToHom s ≫ ψ ≫ eqToHom t) :
    IsIso ((i ◁ ε) ▷ q) := by
  rw [whisker_assoc, hε, whiskerLeft_comp, whiskerLeft_comp, identity_pasting ψ h k u]
  infer_instance

private theorem identity_arrow (v : U ⟶ V) :
    Arrow.mk ((λ_ v).hom ≫ (ρ_ v).inv) = Arrow.mk (𝟙 v) := by
  rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp]
  have z := Arrow.arrow_mk_comp_eqToHom (𝟙 v) (Strict.comp_id v).symm
  rw [Category.id_comp (eqToHom (Strict.comp_id v).symm)] at z
  exact z

end Identity

private theorem adjoint {L : Type*} [Bicategory L] {U W : L}
    {p : W ⟶ U} {i : U ⟶ W} (e : i ≫ p = 𝟙 U) (ε : p ≫ i ⟶ 𝟙 W)
    [IsIso (i ◁ ε)] [IsIso (ε ▷ p)] : ∃ a : i ⊣ p, a.unit = eqToHom e.symm := by
  apply (MinimalAdjunction.exists_adjunction_with_unit_iff _).mpr
  refine ⟨ε, ?_, ?_⟩
  · unfold leftZigzag bicategoricalComp
    infer_instance
  · unfold rightZigzag bicategoricalComp
    infer_instance

section

variable (r : C ⟶ B)

local notation "L" => of (comma K r (𝟙 B))
local notation "l₀" => ofHom (commaP0 K r (𝟙 B))
local notation "l₁" => ofHom (commaP1 K r (𝟙 B))
local notation "ψ" => commaCell K r (𝟙 B)

/-- The identity of r gives a strict left adjoint section of the domain projection. -/
theorem identity_section :
    ∃ s : StrictLeftAdjointRightInverse l₀, s.left ≫ l₁ = ofHom r := by
  obtain ⟨i, h, k, u⟩ := comma_oneCellInduction K r (𝟙 B) (𝟙 (of C)) (ofHom r)
    ((λ_ (ofHom r)).hom ≫ (ρ_ (ofHom r)).inv)
  have hi := u.trans (identity_arrow (ofHom r))
  have e : (l₀ ≫ i) ≫ l₀ = 𝟙 L ≫ l₀ := by
    rw [Strict.id_comp, Strict.assoc, h, Strict.comp_id]
  have s : (l₀ ≫ i) ≫ l₁ = l₀ ≫ ofHom r := by rw [Strict.assoc, k]
  have t : l₁ ≫ 𝟙 (of B) = 𝟙 L ≫ l₁ := by rw [Strict.id_comp, Strict.comp_id]
  obtain ⟨ε, a, b⟩ := comma_twoCellInduction K r (𝟙 B) (a := l₀ ≫ i) (a' := 𝟙 L)
    (eqToHom e) (eqToHom s ≫ ψ ≫ eqToHom t)
    (lift_square (p := l₀) (q := l₁) (i := i) (r := ofHom r) ψ h k hi e s t)
  have : IsIso (i ◁ ε) := comma_twoCellConservativity K r (𝟙 B) (i ◁ ε)
    (by rw [whisker_assoc, a]; infer_instance)
    (section_iso (p := l₀) (q := l₁) (i := i) (r := ofHom r) ψ h k hi ε s t b)
  have : IsIso (ε ▷ l₀) := by rw [a]; infer_instance
  obtain ⟨d, hd⟩ := adjoint h ε
  exact ⟨⟨i, h, d, hd⟩, k⟩

end

private theorem lift_components {L : Type*} [Category* L] {S T U V : L} [HasBinaryProduct U V]
    (k : S ⟶ T) (x : T ⟶ U) (y : T ⟶ V) (a : S ⟶ U) (b : S ⟶ V)
    (h : k ≫ prod.lift x y = prod.lift a b) : k ≫ x = a ∧ k ≫ y = b := by
  constructor
  · simpa only [Category.assoc, prod.lift_fst] using congrArg (fun j ↦ j ≫ prod.fst) h
  · simpa only [Category.assoc, prod.lift_snd] using congrArg (fun j ↦ j ≫ prod.snd) h

private theorem comp_unit {L : Type*} [Bicategory L] {T U V : L}
    {l : T ⟶ U} {m : U ⟶ V} {u : U ⟶ T} {v : V ⟶ U}
    (a : l ⊣ u) (b : m ⊣ v) [IsIso a.unit] [IsIso b.unit] :
    IsIso (a.comp b).unit := by
  change IsIso (Bicategory.Adjunction.compUnit a b)
  unfold Bicategory.Adjunction.compUnit bicategoricalComp
  infer_instance

/-- Transport the identity section along the fibered equivalence. Its other
projection is the original representing functor, even before taking isomorphism classes. -/
theorem of_representation (r : C ⟶ B) (H : CommaLeftRepresentedBy K g f r) :
    ∃ (i : of C ⟶ P) (a : i ⊣ p₀), IsIso a.unit ∧ i ≫ p₁ = ofHom r := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨e⟩ := H
  let d : Bicategory.Equivalence P (of (comma K r (𝟙 B))) := mapEquivalence (forgetSlice K (B ⨯ C))
    (mapEquivalence (Slice.comparisonTwoFunctor K (B ⨯ C)) e)
  obtain ⟨s, hs⟩ := identity_section K r
  have w : d.hom ≫ ofHom (commaP0 K r (𝟙 B)) = p₀ := by
    have t : e.hom.left ≫ commaProjection K r (𝟙 B) = commaProjection K g f :=
      Slice.triangle e.hom
    rw [commaProjection_eq_prod_lift, commaProjection_eq_prod_lift] at t
    exact (lift_components _ _ _ _ _ t).2
  have w₀ : d.inv ≫ p₁ = ofHom (commaP1 K r (𝟙 B)) := by
    have t : e.inv.left ≫ commaProjection K g f = commaProjection K r (𝟙 B) :=
      Slice.triangle e.inv
    rw [commaProjection_eq_prod_lift, commaProjection_eq_prod_lift] at t
    exact (lift_components _ _ _ _ _ t).1
  let j := Bicategory.Equivalence.mkOfAdjointifyCounit d.counit.symm d.unit.symm
  have : IsIso j.adj.unit := j.unit.isIso_hom
  have : IsIso s.adjunction.unit := by rw [s.unit_eq]; infer_instance
  rw [← w]
  refine ⟨_, s.adjunction.comp j.adj, comp_unit s.adjunction j.adj, ?_⟩
  erw [Strict.assoc, w₀, hs]

/-- Dual of 3.5.12 for the domain projection. -/
theorem representable_iff :
    CommaLeftRepresentable K g f ↔ HasLeftAdjointRightInverse p₀ := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨i, a, ha, -⟩ := of_representation K f g r h
    exact ⟨i, a, ha⟩
  · rintro ⟨i, a, ha⟩
    exact ⟨_, represents K f g a⟩

theorem isofibration_p₀ : K.isofibrations (commaP0 K g f) := by
  let : HasConicalTerminal SSet.{v} D := K.terminal
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  have h : K.isofibrations (prod.snd : B ⨯ C ⟶ C) :=
    K.isofibration_of_isPullback (IsPullback.of_hasBinaryProduct' B C)
      (K.isofibration_to_terminal terminalIsTerminal (terminal.from B))
  have hp := K.isofibration_comp (isofibration_commaProjection K g f) h
  rw [commaProjection_eq_prod_lift, prod.lift_snd] at hp
  exact hp

/-- The comma object over the parameter of the first leg. -/
abbrev commaOver : K.Slice C :=
  Slice.mk (commaP0 K g f) (isofibration_p₀ K f g)

/-- Dual of Corollary 3.6.10, using initiality in the enriched slice. -/
theorem representable_iff_fiberedInitial :
    CommaLeftRepresentable K g f ↔ (commaOver K f g).HasFiberedInitial :=
  (representable_iff K f g).trans (commaOver K f g).hasFiberedInitial_iff.symm

/-- Keep the given initial element, including its chosen adjunction. -/
@[expose] def ofFibered {r : of (Slice.identity K C) ⟶ of (commaOver K f g)}
    (b : r ⊣ ofHom (commaOver K f g).toIdentity) : StrictLeftAdjointRightInverse p₀ where
  left := ofHom (show Slice.identity K C ⟶ commaOver K f g from r).left
  isSection := (commaOver K f g).isSection r
  adjunction := (commaOver K f g).ambientInitialAdjunction b
  unit_eq := (commaOver K f g).ambientInitialAdjunction_unit b

/-- The representing functor and the absolute lifting encoded by the
specified section, without replacing the adjunction. -/
theorem strict_absolute (s : StrictLeftAdjointRightInverse p₀) :
    ∃ ρ : ofHom g ⟶ (s.left ≫ p₁) ≫ ofHom f,
      Arrow.mk ρ = Arrow.mk (s.left ◁ φ) ∧
      Nonempty (LeftLift.IsAbsKan (LeftLift.mk (s.left ≫ p₁) ρ)) := by
  have : IsIso s.adjunction.unit := by rw [s.unit_eq]; infer_instance
  exact ⟨_, strict_cell (q := p₁) (p := p₀) (f := ofHom f) (g := ofHom g) φ s,
    absolute K f g s.adjunction⟩

end CommaLeftSection

end

end LeanFormalizations.InfinityCosmos
