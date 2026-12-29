module

public import RiehlVerity.InfinityCosmos.CommaLeftSection
public import RiehlVerity.InfinityCosmos.CommaRightSection
public import RiehlVerity.InfinityCosmos.ConeRepresentability
public import RiehlVerity.InfinityCosmos.InitialElementCriterion

/-!
# Limits as terminal cones and colimits as initial cocones

[Elements 4.3.2–3, p. 109](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=123).
For one diagram, use ordinary terminal and initial elements in the
comma objects. The unique 2-cell into the terminal parameter identifies
the counit or unit, so the restricted comma cell itself exhibits the
limit or colimit. For a family, the corresponding criterion is in the
enriched slice over the parameter.
-/

public section

open CategoryTheory Limits Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory AbsoluteLifting

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {T A B C : D}
    (K : InfinityCosmos D)

namespace TerminalCones

section

variable (hT : IsTerminal T) (p : B ⟶ T) (i : of T ⟶ of B)

include K in
private theorem terminal (h : IsTerminalElement hT i) :
    ∃ s : StrictRightAdjointRightInverse (ofHom p), s.right = i := by
  unfold IsTerminalElement at h
  rw [hT.hom_ext (hT.from B) p] at h
  obtain ⟨a⟩ := h
  exact ⟨⟨i, hT.hom_ext _ _, a, (terminalTwoCellUnique K hT T _ _).uniq _⟩, rfl⟩

include K in
private theorem initial (h : IsInitialElement hT i) :
    ∃ s : StrictLeftAdjointRightInverse (ofHom p), s.left = i := by
  unfold IsInitialElement at h
  rw [hT.hom_ext (hT.from B) p] at h
  obtain ⟨a⟩ := h
  exact ⟨⟨i, hT.hom_ext _ _, a, (terminalTwoCellUnique K hT T _ _).uniq _⟩, rfl⟩

include K in
private theorem right_iff :
    HasRightAdjointRightInverse (ofHom p) ↔ ∃ j, IsTerminalElement hT (A := B) j := by
  constructor
  · rintro ⟨j, a, -⟩
    refine ⟨j, ?_⟩
    unfold IsTerminalElement
    rw [hT.hom_ext (hT.from B) p]
    exact ⟨a⟩
  · rintro ⟨j, h⟩
    obtain ⟨s, -⟩ := terminal K hT p j h
    exact ⟨s.right, s.adjunction, by rw [s.counit_eq]; infer_instance⟩

include K in
private theorem left_iff :
    HasLeftAdjointRightInverse (ofHom p) ↔ ∃ j, IsInitialElement hT (A := B) j := by
  constructor
  · rintro ⟨j, a, -⟩
    refine ⟨j, ?_⟩
    unfold IsInitialElement
    rw [hT.hom_ext (hT.from B) p]
    exact ⟨a⟩
  · rintro ⟨j, h⟩
    obtain ⟨s, -⟩ := initial K hT p j h
    exact ⟨s.left, s.adjunction, by rw [s.unit_eq]; infer_instance⟩

end

variable (hT : IsTerminal T) (f : B ⟶ A) (g : T ⟶ A)

/-- Preserve the specified point and the actual comma cell. -/
theorem terminal_absolute (i : of T ⟶ of (comma K f g)) (h : IsTerminalElement hT i) :
    ∃ ρ : (i ≫ ofHom (commaP0 K f g)) ≫ ofHom f ⟶ ofHom g,
      Arrow.mk ρ = Arrow.mk (i ◁ commaCell K f g) ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk (i ≫ ofHom (commaP0 K f g)) ρ)) := by
  obtain ⟨s, rfl⟩ := terminal K hT (commaP1 K f g) i h
  exact CommaRightSection.strict_absolute K f g s

/-- The initial point gives an absolute left lifting with its own vertex. -/
theorem initial_absolute (i : of T ⟶ of (comma K g f)) (h : IsInitialElement hT i) :
    ∃ η : ofHom g ⟶ (i ≫ ofHom (commaP1 K g f)) ≫ ofHom f,
      Arrow.mk η = Arrow.mk (i ◁ commaCell K g f) ∧
      Nonempty (LeftLift.IsAbsKan (LeftLift.mk (i ≫ ofHom (commaP1 K g f)) η)) := by
  obtain ⟨s, rfl⟩ := initial K hT (commaP0 K g f) i h
  exact CommaLeftSection.strict_absolute K f g s

end TerminalCones

open TerminalCones

namespace DiagramLimits

variable (J : SSet.{v}) (A : D)

/-- Remark 4.3.3 in the slice over the entire parameter object. -/
theorem hasLimit_iff_fiberedTerminal (d : C ⟶ (K.cotensor J A).obj) :
    HasLimit K J A (ofHom d) ↔
      (CommaRightSection.commaOver K (K.cotensor J A).diagonal d).HasFiberedTerminal :=
  (hasLimit_iff_rightRepresentable K J A d).trans
    (CommaRightSection.representable_iff_fiberedTerminal K _ d)

theorem hasColimit_iff_fiberedInitial (d : C ⟶ (K.cotensor J A).obj) :
    HasColimit K J A (ofHom d) ↔
      (CommaLeftSection.commaOver K (K.cotensor J A).diagonal d).HasFiberedInitial :=
  (hasColimit_iff_leftRepresentable K J A d).trans
    (CommaLeftSection.representable_iff_fiberedInitial K _ d)

variable (hT : IsTerminal T) (d : T ⟶ (K.cotensor J A).obj)

/-- Proposition 4.3.2(i). -/
theorem hasLimit_iff_terminalCone :
    HasLimit K J A (ofHom d) ↔
      ∃ i : of T ⟶ of (comma K (K.cotensor J A).diagonal d), IsTerminalElement hT i :=
  (hasLimit_iff_rightRepresentable K J A d).trans
    ((CommaRightSection.representable_iff K _ d).trans (right_iff K hT _))

theorem isLimit_of_terminalCone (i : of T ⟶ of (comma K (K.cotensor J A).diagonal d))
    (h : IsTerminalElement hT i) :
    ∃ ρ, Arrow.mk ρ = Arrow.mk (i ◁ commaCell K (K.cotensor J A).diagonal d) ∧
      IsLimit K J A (ofHom d) (i ≫ ofHom (commaP0 K (K.cotensor J A).diagonal d)) ρ :=
  terminal_absolute K hT (K.cotensor J A).diagonal d i h

/-- Proposition 4.3.2(ii). -/
theorem hasColimit_iff_initialCocone :
    HasColimit K J A (ofHom d) ↔
      ∃ i : of T ⟶ of (comma K d (K.cotensor J A).diagonal), IsInitialElement hT i :=
  (hasColimit_iff_leftRepresentable K J A d).trans
    ((CommaLeftSection.representable_iff K _ d).trans (left_iff K hT _))

theorem isColimit_of_initialCocone (i : of T ⟶ of (comma K d (K.cotensor J A).diagonal))
    (h : IsInitialElement hT i) :
    ∃ η, Arrow.mk η = Arrow.mk (i ◁ commaCell K d (K.cotensor J A).diagonal) ∧
      IsColimit K J A (ofHom d) (i ≫ ofHom (commaP1 K d (K.cotensor J A).diagonal)) η :=
  initial_absolute K hT (K.cotensor J A).diagonal d i h

end DiagramLimits

namespace InternalConeRestriction

open InternalDiagramRestriction

variable [HasBinaryProducts D] {K : InfinityCosmos D} (P : CartesianClosed K)
    (hT : IsTerminal T) (J A : D)

/-- Remark 4.3.3 in the slice over the entire parameter object. -/
theorem hasLimit_iff_fiberedTerminal (d : C ⟶ diagrams P J A) :
    (∃ (s : of C ⟶ of A) (ρ : s ≫ constant₂ P hT J A ⟶ ofHom d), IsLimit P hT ρ) ↔
      (CommaRightSection.commaOver K (constant P hT J A) d).HasFiberedTerminal :=
  (hasLimit_iff_rightRepresentable P hT J A d).trans
    (CommaRightSection.representable_iff_fiberedTerminal K _ d)

theorem hasColimit_iff_fiberedInitial (d : C ⟶ diagrams P J A) :
    (∃ (s : of C ⟶ of A) (η : ofHom d ⟶ s ≫ constant₂ P hT J A), IsColimit P hT η) ↔
      (CommaLeftSection.commaOver K (constant P hT J A) d).HasFiberedInitial :=
  (hasColimit_iff_leftRepresentable P hT J A d).trans
    (CommaLeftSection.representable_iff_fiberedInitial K _ d)

variable (d : T ⟶ diagrams P J A)

/-- Proposition 4.3.2(i). -/
theorem hasLimit_iff_terminalCone :
    (∃ (s : of T ⟶ of A) (ρ : s ≫ constant₂ P hT J A ⟶ ofHom d), IsLimit P hT ρ) ↔
      ∃ i : of T ⟶ of (comma K (constant P hT J A) d), IsTerminalElement hT i :=
  (hasLimit_iff_rightRepresentable P hT J A d).trans
    ((CommaRightSection.representable_iff K _ d).trans (right_iff K hT _))

theorem isLimit_of_terminalCone (i : of T ⟶ of (comma K (constant P hT J A) d))
    (h : IsTerminalElement hT i) :
    ∃ ρ, Arrow.mk ρ = Arrow.mk (i ◁ commaCell K (constant P hT J A) d) ∧
      IsLimit P hT (J := J) (A := A) (d := ofHom d)
        (s := i ≫ ofHom (commaP0 K (constant P hT J A) d)) ρ :=
  terminal_absolute K hT (constant P hT J A) d i h

/-- Proposition 4.3.2(ii). -/
theorem hasColimit_iff_initialCocone :
    (∃ (s : of T ⟶ of A) (η : ofHom d ⟶ s ≫ constant₂ P hT J A), IsColimit P hT η) ↔
      ∃ i : of T ⟶ of (comma K d (constant P hT J A)), IsInitialElement hT i :=
  (hasColimit_iff_leftRepresentable P hT J A d).trans
    ((CommaLeftSection.representable_iff K _ d).trans (left_iff K hT _))

theorem isColimit_of_initialCocone (i : of T ⟶ of (comma K d (constant P hT J A)))
    (h : IsInitialElement hT i) :
    ∃ η, Arrow.mk η = Arrow.mk (i ◁ commaCell K d (constant P hT J A)) ∧
      IsColimit P hT (J := J) (A := A) (d := ofHom d)
        (s := i ≫ ofHom (commaP1 K d (constant P hT J A))) η :=
  initial_absolute K hT (constant P hT J A) d i h

end InternalConeRestriction

end LeanFormalizations.InfinityCosmos
