module

public import RiehlVerity.InfinityCosmos.CommaPointCriterion
public import LeanFormalizations.InfinityCosmos.ArrowWeakUniversalProperty
import RiehlVerity.InfinityCosmos.CosmologicalAdjunctionCreation
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Zero elements and based elements in an ∞-cosmos

[Elements, Definition 4.4.1 and Lemma 4.4.2](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=132).
Cells with target a constant terminal object are unique, even after
an arbitrary change of parameter. Thus the compatibility square for
2-cell induction into the comma object commutes. Conservativity detects
invertibility of the component at the based identity.

Mathlib [bicategorical adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno),
[mates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean)
by Yuma Mizuno and Joël Riou (copyright 2025 Yuma Mizuno),
[strict bicategories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean)
by Yuma Mizuno (copyright 2022), and
[arrow equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134)
by Markus Himmel (copyright 2020). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.BasedElements

open HomotopyTwoCategory

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    {T A X : D} (hT : IsTerminal T) (i : of T ⟶ of A)

/-- The very same point is left and right adjoint to the projection. -/
def IsZeroElement : Prop := IsInitialElement hT i ∧ IsTerminalElement hT i

/-- Elements 4.4.1, with the terminal probe made explicit. -/
def IsPointed (A : D) : Prop := ∃ z : of T ⟶ of A, IsZeroElement hT z

local notation "p" => ofHom (hT.from A)

include K in
private theorem terminalOfUnit (η : 𝟙 (of A) ⟶ p ≫ i) [IsIso (i ◁ η)] :
    ∃ a : Bicategory.Adjunction p i, a.unit = η := by
  let ε := eqToHom (show i ≫ p = 𝟙 (of T) from hT.hom_ext _ _)
  apply (MinimalAdjunction.exists_adjunction_with_unit_iff _).mpr
  refine ⟨ε, ?_, ?_⟩
  · have e : 𝟙 (of A) ≫ p = p ≫ 𝟙 (of T) := hT.hom_ext _ _
    have h : leftZigzag η ε = eqToHom e := (terminalTwoCellUnique K hT A _ _).uniq _
    rw [h]
    infer_instance
  · unfold rightZigzag bicategoricalComp ε
    infer_instance

include K in
private theorem toTerminal (ht : IsTerminalElement hT i) (x y : of X ⟶ of A)
    (e : y = ofHom (hT.from X) ≫ i) : Nonempty (Unique (x ⟶ y)) := by
  obtain ⟨a⟩ := ht
  rw [e]
  let := terminalTwoCellUnique K hT X (x ≫ p) (ofHom (hT.from X))
  exact ⟨a.homEquiv₂.symm.unique⟩

private theorem isoOfUnique {B : Type*} [Category* B] {x y : B} (m : x ⟶ y)
    (e : x = y) (u : Nonempty (Unique (x ⟶ y))) : IsIso m := by
  obtain ⟨w⟩ := u
  rw [Subsingleton.elim m (eqToHom e)]
  infer_instance

include K in
/-- The component test uses just the two components at the proposed zero. -/
theorem zero_iff :
    IsZeroElement hT i ↔ ∃ (ε : p ≫ i ⟶ 𝟙 (of A)) (η : 𝟙 (of A) ⟶ p ≫ i),
      IsIso (i ◁ ε) ∧ IsIso (i ◁ η) := by
  constructor
  · rintro ⟨ha, hb⟩
    have e : i ≫ p ≫ i = ofHom (hT.from T) ≫ i := by
      rw [← Strict.assoc, show i ≫ p = ofHom (hT.from T) from hT.hom_ext _ _]
    have f : i ≫ 𝟙 (of A) = i ≫ p ≫ i := by
      rw [e, show ofHom (hT.from T) = 𝟙 (of T) from hT.hom_ext _ _,
        Strict.id_comp, Strict.comp_id]
    refine ⟨ha.some.counit, hb.some.unit, isoOfUnique _ f.symm ?_, isoOfUnique _ f ?_⟩
    · rw [e]
      exact (isInitialElement_iff K hT i).mp ha _ _
    · exact toTerminal K hT i hb _ _ e
  · rintro ⟨ε, η, hε, hη⟩
    obtain ⟨a, _⟩ := initialAdjunctionOfComponent K hT i ε
    obtain ⟨b, _⟩ := terminalOfUnit K hT i η
    exact ⟨⟨a⟩, ⟨b⟩⟩

include K in
/-- The specified cells are recovered in the hom-category, including their endpoints. -/
theorem families (ε : p ≫ i ⟶ 𝟙 (of A)) (η : 𝟙 (of A) ⟶ p ≫ i)
    [IsIso (i ◁ ε)] [IsIso (i ◁ η)] :
    ∃ (a : Bicategory.Adjunction i p) (b : Bicategory.Adjunction p i)
      (ρ ξ : of A ⟶ of (K.cotensor Δ[1] A).obj),
      a.counit = ε ∧ b.unit = η ∧
      Arrow.mk (ρ ◁ (K.cotensor Δ[1] A).genericArrow) = Arrow.mk ε ∧
      Arrow.mk (ξ ◁ (K.cotensor Δ[1] A).genericArrow) = Arrow.mk η := by
  obtain ⟨a, ha, _⟩ := initialAdjunctionOfComponent K hT i ε
  obtain ⟨b, hb⟩ := terminalOfUnit K hT i η
  obtain ⟨ρ, hρ⟩ := exists_genericArrowPasting_obj K A A ε
  obtain ⟨ξ, hξ⟩ := exists_genericArrowPasting_obj K A A η
  exact ⟨a, b, ρ, ξ, ha, hb, hρ, hξ⟩

variable (t : T ⟶ A) (ht : IsTerminalElement hT (ofHom t))

local notation "P" => of (comma K t (𝟙 A))
local notation "p₀" => ofHom (commaP0 K t (𝟙 A))
local notation "p₁" => ofHom (commaP1 K t (𝟙 A))
local notation "φ" => commaCell K t (𝟙 A)

include K ht

private theorem into (a b : of X ⟶ P) (e : b ≫ p₁ = ofHom (hT.from X) ≫ ofHom t) :
    Nonempty (a ⟶ b) := by
  let u := terminalTwoCellUnique K hT X (a ≫ p₀) (b ≫ p₀)
  obtain ⟨v⟩ := toTerminal K hT (ofHom t) ht (a ≫ p₁) (b ≫ p₁) e
  obtain ⟨w⟩ := toTerminal K hT (ofHom t) ht (a ≫ p₀ ≫ ofHom t)
    (b ≫ p₁ ≫ 𝟙 (of A)) (by rw [← Strict.assoc, Strict.comp_id, e])
  obtain ⟨τ, _⟩ := comma_twoCellInduction K t (𝟙 A) (a := a) (a' := b)
    u.default v.default ((w.uniq _).trans (w.uniq _).symm)
  exact ⟨τ⟩

private theorem atPoint (x y : of T ⟶ P) (hx : x ≫ p₁ = ofHom t)
    (hy : y ≫ p₁ = ofHom t) (τ : x ⟶ y) : IsIso τ := by
  apply comma_twoCellConservativity K t (𝟙 A) τ
  · exact isoOfUnique _ (hT.hom_ext _ _) ⟨terminalTwoCellUnique K hT T _ _⟩
  · apply isoOfUnique _ (hx.trans hy.symm)
    exact toTerminal K hT (ofHom t) ht _ _ (by
      rw [hy, show ofHom (hT.from T) = 𝟙 (of T) from hT.hom_ext _ _, Strict.id_comp])

/-- Every point of the based object with target t represents the identity
in hA. Equality is on represented arrows. -/
theorem identity (z : of T ⟶ P) (hz : z ≫ p₁ = ofHom t) :
    Arrow.mk (z ◁ φ) = Arrow.mk (𝟙 (ofHom t)) := by
  have e : z ≫ p₁ ≫ 𝟙 (of A) = ofHom t := by rw [← Strict.assoc, Strict.comp_id, hz]
  have f : z ≫ p₀ ≫ ofHom t = ofHom t := by
    rw [← Strict.assoc, show z ≫ p₀ = 𝟙 (of T) from hT.hom_ext _ _, Strict.id_comp]
  obtain ⟨u⟩ := toTerminal K hT (ofHom t) ht (z ≫ p₀ ≫ ofHom t)
    (z ≫ p₁ ≫ 𝟙 (of A)) (by
      rw [e, show ofHom (hT.from T) = 𝟙 (of T) from hT.hom_ext _ _, Strict.id_comp])
  exact (Arrow.mk_eq_mk_iff _ _).mpr ⟨f, e, (u.uniq _).trans (u.uniq _).symm⟩

/-- Elements 4.4.2. Every representative over t is zero in the actual comma object. -/
theorem zero (z : of T ⟶ P) (hz : z ≫ p₁ = ofHom t) : IsZeroElement hT z := by
  constructor
  · obtain ⟨s, hs⟩ := CommaLeftSection.identity_section K t
    obtain ⟨τ⟩ := into K hT t ht z s.left (by
      rw [hs, show ofHom (hT.from T) = 𝟙 (of T) from hT.hom_ext _ _, Strict.id_comp])
    have := atPoint K hT t ht z s.left hz hs τ
    unfold IsInitialElement
    rw [hT.hom_ext (hT.from _) (commaP0 K t (𝟙 A))]
    exact ⟨transportLeftAdjoint s.adjunction (asIso τ)⟩
  · let q := ofHom (hT.from (comma K t (𝟙 A)))
    obtain ⟨η⟩ := into K hT t ht (𝟙 P) (q ≫ z) (by rw [Strict.assoc, hz])
    have : IsIso (z ◁ η) := atPoint K hT t ht _ _
      (by rw [Strict.comp_id, hz])
      (by rw [← Strict.assoc, show z ≫ q = 𝟙 (of T) from hT.hom_ext _ _, Strict.id_comp, hz])
      (z ◁ η)
    obtain ⟨a, _⟩ := terminalOfUnit K hT z η
    exact ⟨a⟩

/-- The based identity exists and exhibits pointedness. -/
theorem based :
    ∃ z : of T ⟶ P, z ≫ p₁ = ofHom t ∧ Arrow.mk (z ◁ φ) = Arrow.mk (𝟙 (ofHom t)) ∧
      IsZeroElement hT z := by
  obtain ⟨s, hs⟩ := CommaLeftSection.identity_section K t
  exact ⟨s.left, hs, identity K hT t ht _ hs, zero K hT t ht _ hs⟩

theorem pointed : IsPointed hT (comma K t (𝟙 A)) := by
  obtain ⟨z, _, _, h⟩ := based K hT t ht
  exact ⟨z, h⟩

omit ht in
/-- Conversely the codomain projection at any zero is a trivial fibration
carrying the based identity to the original zero. -/
theorem presentation (h : IsZeroElement hT (ofHom t)) :
    K.isofibrations (commaP1 K t (𝟙 A)) ∧ IsRepresentableEquivalence (commaP1 K t (𝟙 A)) ∧
      ∃ z : of T ⟶ P, IsZeroElement hT z ∧ z ≫ p₁ = ofHom t ∧
        Arrow.mk (z ◁ φ) = Arrow.mk (𝟙 (ofHom t)) := by
  obtain ⟨hf, he⟩ := (CommaPointCriterion.initial_iff K hT t).mp h.1
  obtain ⟨z, hz, hi, hzero⟩ := based K hT t h.2
  exact ⟨hf, he, z, hzero, hz, hi⟩

end
end LeanFormalizations.InfinityCosmos.BasedElements
