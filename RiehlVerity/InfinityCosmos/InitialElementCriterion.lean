module

public import RiehlVerity.InfinityCosmos.FixedCounitEquivalence
public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryProducts
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Initial elements and their universal property

Riehl–Verity, *Elements*, [Definition 2.2.1, Lemma 2.2.2][minimal] and
[Lemma 2.2.5][universal]. Use the conical terminal object through its
2-terminal property. The prescribed-counit criterion keeps the original
transformation. The converse to representable initiality needs only the
generic element and the proposed initial element itself.

[minimal]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=61
[universal]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=62

Mathlib's [bicategorical adjunctions][adj] by Yuma Mizuno and Fernando Chu
and [adjunction transposes][mates] by Yuma Mizuno and Joël Riou are used
under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L48-L97
[mates]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L88-L116
-/

@[expose] public section

open CategoryTheory Limits SimplicialCategory Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {T A : C}
    (K : InfinityCosmos C) (hT : IsTerminal T) (i : of T ⟶ of A)

/-- An initial element is left adjoint to the unique map to the terminal object. -/
def IsInitialElement : Prop :=
  Nonempty (Bicategory.Adjunction i (ofHom (hT.from A)))

/-- A terminal element is right adjoint to the unique map to the terminal object. -/
def IsTerminalElement : Prop :=
  Nonempty (Bicategory.Adjunction (ofHom (hT.from A)) i)

variable (ε : ofHom (hT.from A) ≫ i ⟶ 𝟙 (of A))

/-- The unique unit candidate is the equality cell since i is a section. -/
def initialUnit : 𝟙 (of T) ⟶ i ≫ ofHom (hT.from A) :=
  eqToHom (show 𝟙 (of T) = i ≫ ofHom (hT.from A) from hT.hom_ext _ _)

/-- The component at i, identified with an endomorphism using the section
equation and the two unitors. -/
def initialComponent : i ⟶ i :=
  (λ_ i).inv ≫ leftZigzag (initialUnit hT i) ε ≫ (ρ_ i).hom

/-- Normalizing the endpoints does not affect invertibility of the whiskered cell. -/
theorem isIso_initialComponent_iff :
    IsIso (initialComponent hT i ε) ↔ IsIso (i ◁ ε) := by
  unfold initialComponent leftZigzag bicategoricalComp initialUnit
  rw [isIso_comp_left_iff, isIso_comp_right_iff, isIso_comp_left_iff, isIso_comp_left_iff]

include K in
/-- Elements 2.2.2. Invertibility only at i suffices. The adjunction
has precisely the supplied counit and the unique unit. -/
theorem initialAdjunctionOfComponent [IsIso (i ◁ ε)] :
    ∃ a : Bicategory.Adjunction i (ofHom (hT.from A)),
      a.counit = ε ∧ a.unit = initialUnit hT i := by
  let p := ofHom (hT.from A)
  have h₁ : IsIso (leftZigzag (initialUnit hT i) ε) := by
    unfold leftZigzag bicategoricalComp initialUnit
    infer_instance
  have h₂ : IsIso (rightZigzag (initialUnit hT i) ε) := by
    have e : p ≫ 𝟙 (of T) = 𝟙 (of A) ≫ p := hT.hom_ext _ _
    have h : rightZigzag (initialUnit hT i) ε = eqToHom e :=
      (terminalTwoCellUnique K hT A _ _).uniq _
    rw [h]
    infer_instance
  obtain ⟨a, ha⟩ := (MinimalAdjunction.exists_adjunction_with_counit_iff ε).mpr
    ⟨initialUnit hT i, h₁, h₂⟩
  exact ⟨a, ha, (terminalTwoCellUnique K hT T _ _).uniq _⟩

include K in
/-- After identifying the endpoints, the given component must be the identity. -/
theorem initialComponent_eq_id [IsIso (i ◁ ε)] : initialComponent hT i ε = 𝟙 i := by
  obtain ⟨a, he, hu⟩ := initialAdjunctionOfComponent K hT i ε
  rw [initialComponent, ← he, ← hu, a.left_triangle]
  simp

include K in
/-- Elements 2.2.5. Test the constant at i against all generalized elements.
The hom-category transpose turns this into uniqueness of cells landing in T. -/
theorem isInitialElement_iff :
    IsInitialElement hT i ↔
      ∀ (X : C) (f : of X ⟶ of A), Nonempty (Unique (ofHom (hT.from X) ≫ i ⟶ f)) := by
  constructor
  · rintro ⟨a⟩ X f
    let := terminalTwoCellUnique K hT X (ofHom (hT.from X)) (f ≫ ofHom (hT.from A))
    exact ⟨a.homEquiv₂.unique⟩
  · intro h
    obtain ⟨u⟩ := h A (𝟙 (of A))
    obtain ⟨v⟩ := h T i
    let ε := u.default
    -- The test at i identifies every endomorphism of i with its identity.
    let s : 𝟙 (of T) ≅ ofHom (hT.from T) := eqToIso (hT.hom_ext _ _)
    let l := (λ_ i).symm ≪≫ whiskerRightIso s i
    have he : initialComponent hT i ε = 𝟙 i := by
      apply (Iso.homCongr l (Iso.refl i)).injective
      exact (v.uniq _).trans (v.uniq _).symm
    have : IsIso (i ◁ ε) := (isIso_initialComponent_iff hT i ε).mp (by rw [he]; infer_instance)
    obtain ⟨a, _, _⟩ := initialAdjunctionOfComponent K hT i ε
    exact ⟨a⟩

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
