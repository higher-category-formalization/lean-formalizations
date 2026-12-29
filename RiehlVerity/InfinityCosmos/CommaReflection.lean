module

public import RiehlVerity.InfinityCosmos.ExternalFullyFaithfulReflection
public import RiehlVerity.InfinityCosmos.FullyFaithfulComma
public import RiehlVerity.InfinityCosmos.LeftLiftingCommaCriterion
public import RiehlVerity.InfinityCosmos.InitialUniversalDiagrams
public import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import LeanFormalizations.Quasicategories.DiscreteTargetLabels
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# Reflection via comma comparisons and the failure of preservation

[Elements, Exercise 3.5.iii](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=106), printed p. 92.
Use Corollary 3.5.6(iv) on the functor and Theorem 3.5.3 on the
**specified** image comparison. The reflection squares of 2.4.7
then recover absoluteness of the original cone and cocone.

Reversing this proof would require testing the image against arbitrary
objects of the target. The inclusion of one point into two discrete
points is fully faithful even representably. The other point tests
both its failure to preserve the empty limit and its failure to
preserve the empty colimit. The point construction follows
EligibleAdjunctionRepresentativesTests and the constant Kan calculation
follows EnrichedRelationTester.

Mathlib, Apache-2.0 (see LICENSES/Mathlib-Apache-2.0.txt).
[Bicategory laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean)
and [strict laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean)
by Yuma Mizuno (copyright 2021–2023),
[simplicial edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean)
by Joël Riou and Arnoud van der Leer (copyright 2025 Joël Riou).
-/

@[expose] public section

open CategoryTheory Bicategory SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.CommaReflection

open HomotopyTwoCategory AbsoluteLifting FullyFaithfulLifting

noncomputable section

section Reflection

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {A B D : C} (f : A ⟶ B)
    (h : ∃ e : Bicategory.Equivalence (of (intervalSlice K A)) (of (commaSlice K f f)),
      e.hom = ofHom (fullyFaithfulCommaComparison K f))

include h

private theorem post (X : C) : Nonempty (postcomp (of X) (ofHom f)).FullyFaithful :=
  (isAbsKan_identityRightLift_iff_fullyFaithful _).mp
    ((fullyFaithfulCommaCriterion K f).2.2.mpr h) (of X)

section External

open DiagramLimits SimplicialCotensor

variable (J : SSet.{v}) {d : of D ⟶ diagrams K J A} {s : of D ⟶ of A}
local notation "G" => action (K.cotensor J)
local notation "ΔB" => constant K J B

/-- If the image cone gives the specified equivalence over the ordered
product, then the original family has that cone as a limit. -/
theorem limit (ρ : s ≫ constant K J A ⟶ d)
    (H : ∃ e : Bicategory.Equivalence (of (rightRepresentation K (s ≫ ofHom f)))
        (of (commaSlice K ΔB (d ≫ (G).map (ofHom f)))),
      e.hom = ofHom (rightLiftingCommaSliceHom K ΔB (d ≫ (G).map (ofHom f)) (s ≫ ofHom f)
        (mapCone K J (ofHom f) ρ))) :
    IsLimit K J A d s ρ :=
  isLimit_of_mapCone K J f (post K f h) ρ
    ((rightLifting_isAbsKan_iff_commaSliceEquivalence K ΔB (d ≫ (G).map (ofHom f)) (s ≫ ofHom f)
      (mapCone K J (ofHom f) ρ)).mpr H)

/-- The corresponding image cocone comparison has the opposite comma order. -/
theorem colimit (η : d ⟶ s ≫ constant K J A)
    (H : ∃ e : Bicategory.Equivalence (of (leftRepresentation K (s ≫ ofHom f)))
        (of (commaSlice K (d ≫ (G).map (ofHom f)) ΔB)),
      e.hom = ofHom (leftLiftingCommaSliceHom K ΔB (d ≫ (G).map (ofHom f)) (s ≫ ofHom f)
        (mapCocone K J (ofHom f) η))) :
    IsColimit K J A d s η :=
  isColimit_of_mapCocone K J f (post K f h) η
    ((leftLifting_isAbsKan_iff_commaSliceEquivalence K ΔB (d ≫ (G).map (ofHom f)) (s ≫ ofHom f)
      (mapCocone K J (ofHom f) η)).mpr H)

end External

section Internal

open InternalFullyFaithfulReflection InternalDiagramRestriction InternalConeRestriction

variable [Limits.HasBinaryProducts C] (S : K.CartesianClosed) {T : C} (hT : Limits.IsTerminal T)
    {J : C} {d : of D ⟶ of (diagrams S J A)} {s : of D ⟶ of A}

local notation "G" => powerMap₂ S J f
local notation "ΔB" => constant₂ S hT J B

/-- The same test for diagrams indexed internally. -/
theorem internalLimit (ρ : s ≫ constant₂ S hT J A ⟶ d)
    (H : ∃ e : Bicategory.Equivalence (of (rightRepresentation K (s ≫ ofHom f)))
        (of (commaSlice K ΔB (d ≫ G))),
      e.hom = ofHom (rightLiftingCommaSliceHom K ΔB (d ≫ G) (s ≫ ofHom f)
        (mapCone S hT f ρ))) :
    IsLimit S hT ρ :=
  isLimit_of_mapCone S hT f (post K f h) ρ
    ((rightLifting_isAbsKan_iff_commaSliceEquivalence K ΔB (d ≫ G) (s ≫ ofHom f)
      (mapCone S hT f ρ)).mpr H)

/-- Internal colimits use the left comparison. -/
theorem internalColimit (η : d ⟶ s ≫ constant₂ S hT J A)
    (H : ∃ e : Bicategory.Equivalence (of (leftRepresentation K (s ≫ ofHom f)))
        (of (commaSlice K (d ≫ G) ΔB)),
      e.hom = ofHom (leftLiftingCommaSliceHom K ΔB (d ≫ G) (s ≫ ofHom f)
        (mapCocone S hT f η))) :
    IsColimit S hT η :=
  isColimit_of_mapCocone S hT f (post K f h) η
    ((leftLifting_isAbsKan_iff_commaSliceEquivalence K ΔB (d ≫ G) (s ≫ ofHom f)
      (mapCocone S hT f η)).mpr H)

end Internal
end Reflection

section Failure

open MonoidalCategory SSet Quasicategories.DiscreteTargetLabels

open scoped SSet.modelCategoryQuillen Bicategory
private abbrev K₀ := quasicategoryInfinityCosmos.{0}

private def star : QCat.{0} :=
  ⟨𝟙_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2
    ⟨innerFibrations.of_isIso _⟩⟩

private def pt : Limits.IsTerminal star :=
  Limits.IsTerminal.ofUniqueHom
    (fun Q ↦ ObjectProperty.homMk (CartesianMonoidalCategory.isTerminalTensorUnit.from Q.obj))
    (fun _ _ ↦ ObjectProperty.hom_ext _ (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _))

private def two : QCat.{0} := by
  let ht : Limits.IsTerminal (C := SSet.{0}) ((Functor.const _).obj PUnit) :=
    Functor.isTerminalConst _ Limits.Types.isTerminalPUnit
  have : (disc Bool).KanComplex :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (ht.from _) ht).2 (fibration_of_const _)
  exact ⟨disc Bool, inferInstance⟩

private def pick (b : Bool) : star ⟶ two :=
  ObjectProperty.homMk (SSet.const (X := star.obj) (Y := disc Bool) b)

private def e (X : QCat.{0}) : sHom X two ≅ disc (π₀ X.obj → Bool) :=
  (internalHomIso X.obj Bool).symm

private theorem eq_of_cell {X : QCat.{0}} {x y : of X ⟶ of two} (c : x ⟶ y) : x = y := by
  let := K₀.functorSpaceQuasicategory X two
  obtain ⟨a, _⟩ := HomotopyTwoCategory.exists_edge c
  let d := a.map (e X).hom
  apply (homEquiv' X two).injective
  apply (ConcreteCategory.bijective_of_isIso ((e X).hom.app _)).injective
  exact d.src_eq.symm.trans d.tgt_eq

private theorem thin {X : QCat.{0}} {x y : of X ⟶ of two} (m n : x ⟶ y) : m = n := by
  let := K₀.functorSpaceQuasicategory X two
  obtain ⟨a, ha⟩ := HomotopyTwoCategory.exists_edge m
  obtain ⟨b, hb⟩ := HomotopyTwoCategory.exists_edge n
  apply twoCellEquiv.injective
  rw [← ha, ← hb]
  congr 1
  apply Edge.ext
  apply (ConcreteCategory.bijective_of_isIso ((e X).hom.app _)).injective
  exact (a.map (e X).hom).src_eq.trans (b.map (e X).hom).src_eq.symm

private theorem fully (X : QCat.{0}) :
    Nonempty (postcomp (of X) (ofHom (pick false))).FullyFaithful := by
  rw [Functor.FullyFaithful.nonempty_iff_map_bijective]
  intro x y
  let := terminalTwoCellUnique K₀ pt X x y
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, thin (X := X)
    (x := x ≫ ofHom (pick false)) (y := y ≫ ofHom (pick false)) _ _⟩⟩

private theorem ne : ofHom (pick true) ≠ ofHom (pick false) := by
  intro h
  have w : pick true = pick false := h
  have z : true = false := congrArg (fun g : star ⟶ two ↦
    g.hom.app (Opposite.op ⦋0⦌) PUnit.unit) w
  cases z

open DiagramLimits SimplicialCotensor
open scoped Limits

variable {J : SSet.{0}} (hJ : Limits.IsInitial J)

include hJ

private theorem source (d : of star ⟶ diagrams K₀ J star)
    (ρ : 𝟙 (of star) ≫ constant K₀ J star ⟶ d)
    (η : d ⟶ 𝟙 (of star) ≫ constant K₀ J star) :
    IsLimit K₀ J star d (𝟙 _) ρ ∧ IsColimit K₀ J star d (𝟙 _) η := by
  constructor
  · apply (isAbsKan_iff_bijective_rightFactor _).mpr
    intro X h k
    let := terminalTwoCellUnique K₀ pt X k (h ≫ (RightLift.mk (𝟙 (of star)) ρ).lift)
    let := terminalTwoCellUnique K₀ (InitialUniversalDiagrams.emptyTerminal K₀ hJ star)
      X (k ≫ constant K₀ J star) (h ≫ d)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  · apply (isAbsKan_iff_bijective_leftFactor _).mpr
    intro X h k
    let := terminalTwoCellUnique K₀ pt X (h ≫ (LeftLift.mk (𝟙 (of star)) η).lift) k
    let := terminalTwoCellUnique K₀ (InitialUniversalDiagrams.emptyTerminal K₀ hJ star)
      X (h ≫ d) (k ≫ constant K₀ J star)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
private theorem target (d : of star ⟶ diagrams K₀ J two)
    (ρ : (𝟙 (of star) ≫ ofHom (pick false)) ≫ constant K₀ J two ⟶ d)
    (η : d ⟶ (𝟙 (of star) ≫ ofHom (pick false)) ≫ constant K₀ J two) :
    ¬ IsLimit K₀ J two d (𝟙 _ ≫ ofHom (pick false)) ρ ∧
    ¬ IsColimit K₀ J two d (𝟙 _ ≫ ofHom (pick false)) η := by
  let t := InitialUniversalDiagrams.emptyTerminal K₀ hJ two
  let x := ofHom (pick true)
  let y := 𝟙 (of star) ≫ 𝟙 (of star) ≫ ofHom (pick false)
  have n : x ≠ y := by
    dsimp only [x, y]
    rw [Strict.id_comp, Strict.id_comp]
    exact ne
  constructor
  · intro H
    obtain ⟨m, _⟩ := ((isAbsKan_iff_bijective_rightFactor _).mp H (of star) (𝟙 _) x).2
      (terminalTwoCellUnique K₀ t star _ _).default
    exact n (eq_of_cell (X := star) (x := x) (y := y) m)
  · intro H
    obtain ⟨m, _⟩ := ((isAbsKan_iff_bijective_leftFactor _).mp H (of star) (𝟙 _) x).2
      (terminalTwoCellUnique K₀ t star _ _).default
    exact n (eq_of_cell (X := star) (x := y) (y := x) m).symm
local notation "Q" => quasicategoryInfinityCosmos

/-- For every empty shape, one fully faithful inclusion fails both preservation tests.
The two witnesses in the domain have the same vertex and underlying diagram. -/
theorem failure :
    ∃ (A B : QCat.{0}) (f : A ⟶ B) (d : of A ⟶ diagrams Q J A) (s : of A ⟶ of A)
      (ρ : s ≫ constant Q J A ⟶ d) (η : d ⟶ s ≫ constant Q J A),
      (∀ X : QCat.{0}, Nonempty (postcomp (of X) (ofHom f)).FullyFaithful) ∧
      IsLimit Q J A d s ρ ∧ IsColimit Q J A d s η ∧
      ¬ IsLimit Q J B (d ≫ (action ((Q).cotensor J)).map (ofHom f))
        (s ≫ ofHom f) (mapCone Q J (ofHom f) ρ) ∧
      ¬ IsColimit Q J B (d ≫ (action ((Q).cotensor J)).map (ofHom f))
        (s ≫ ofHom f) (mapCocone Q J (ofHom f) η) := by
  let d := constant K₀ J star
  have w := source hJ d (Bicategory.leftUnitor d).hom (Bicategory.leftUnitor d).inv
  refine ⟨star, two, pick false, d, 𝟙 _, (Bicategory.leftUnitor d).hom,
    (Bicategory.leftUnitor d).inv, fully, w.1, w.2, ?_⟩
  apply target hJ

end Failure

end

end LeanFormalizations.InfinityCosmos.CommaReflection
