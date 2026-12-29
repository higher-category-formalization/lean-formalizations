module

public import RiehlVerity.InfinityCosmos.PullbackUnit
public import RiehlVerity.InfinityCosmos.ConeAdjunction
public import LeanFormalizations.Quasicategories.CoherentSquareShapes
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing

import Mathlib.CategoryTheory.Yoneda

/-!
# Pushout and pullback squares in an arbitrary ∞-cosmos

[Elements, Definition 4.3.8](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=125), p. 111.
Identify the two joins with the product of intervals, keeping the horn
inclusions and vertices. The counit of any left adjoint to span restriction
detects pushout squares by the covariant Yoneda test. Both component tests
are also obtained from the original (co)limit hypotheses on the diagonal.

Compare the cospan edge convention in ochachacha’s Book module
[ArrowPullbacks](https://github.com/higher-category-formalization/higher-topos-theory/blob/8e34bba90997acf82bc18dd50e42fedbad927d4d/HigherToposTheory/Chapter6/ArrowPullbacks.lean#L152-L207)
at the mounted revision. Here one join calculation gives both ends of both
triangles. The shapes use Shared's square gluing.
The counit calculation dualizes `PullbackUnit`.

Mathlib [transposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L88-L102)
by Yuma Mizuno and Joël Riou (copyright 2025 Yuma Mizuno),
[whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L81-L116)
by Yuma Mizuno (copyright 2021) and the
[covariant Yoneda test](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Yoneda.lean#L1139)
by Kim Morrison (copyright 2017). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section
open CategoryTheory SimplicialCategory Bicategory SSet
open scoped Simplicial
universe v u
namespace LeanFormalizations.InfinityCosmos.PushoutCounit
open HomotopyTwoCategory DiagramLimits AbsoluteLifting TransposePullback
open LeanFormalizations.Quasicategories SimplicialSquareGluing
noncomputable section

section Shapes

open scoped MonoidalCategory
open CartesianMonoidalCategory

/-- The cone on the cospan and the cocone on the span use the same square,
with the first triangle passing through 01 in both cases. -/
def coneIso : simplicialJoin (Δ[0] : SSet.{v}) Λ[2, 2] ≅ Δ[1] ⊗ Δ[1] :=
  isPushout_cospanCone.isoIsPushout _ _ SimplicialSquareGluing.isPushout.flip

def coconeIso : simplicialJoin (Λ[2, 0] : SSet.{v}) Δ[0] ≅ Δ[1] ⊗ Δ[1] :=
  isPushout_spanCocone.isoIsPushout _ _ SimplicialSquareGluing.isPushout.flip

/-- The actual span under the square. -/
@[expose] def span : (Λ[2, 0] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] :=
  simplicialJoinInl _ _ ≫ coconeIso.hom

/-- Read both ends of a standard triangle from the two maps on its join factors. -/
private theorem ends {X Y Z : SSet.{v}} {p q : ℕ}
    (f : Δ[p] ⟶ X) (g : Δ[q] ⟶ Y) (t : Z ⟶ simplicialJoin X Y)
    (e : simplicialJoin Δ[p] Δ[q] ≅ Z)
    (h : e.hom ≫ t = simplicialJoinBifunctor.map (Prod.mkHom f g)) :
    (simplicialJoinInl _ _ ≫ e.hom) ≫ t = f ≫ simplicialJoinInl X Y ∧
    (simplicialJoinInr _ _ ≫ e.hom) ≫ t = g ≫ simplicialJoinInr X Y := by
  simp only [Category.assoc, h, simplicialJoinInl_naturality, simplicialJoinInr_naturality,
    and_self]

private theorem cone_faces (l : (Δ[1] : SSet.{v}) ⟶ Λ[2, 2]) :
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ cospanConeTriangle l =
      simplicialJoinInl Δ[0] _ ∧
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫ cospanConeTriangle l =
      l ≫ simplicialJoinInr Δ[0] _ := by
  simpa only [simplicialJoinStdIso_inl, simplicialJoinStdIso_inr, Category.id_comp] using
    ends (𝟙 Δ[0]) l (cospanConeTriangle l) (simplicialJoinStdIso 0 1)
      ((simplicialJoinStdIso 0 1).hom_inv_id_assoc
        (simplicialJoinBifunctor.map (Prod.mkHom (𝟙 _) l)))

private theorem cocone_faces (l : (Δ[1] : SSet.{v}) ⟶ Λ[2, 0]) :
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫ spanCoconeTriangle l =
      l ≫ simplicialJoinInl _ Δ[0] ∧
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫ spanCoconeTriangle l =
      simplicialJoinInr _ Δ[0] := by
  simpa only [simplicialJoinStdIso_inl, simplicialJoinStdIso_inr, Category.id_comp] using
    ends l (𝟙 Δ[0]) (spanCoconeTriangle l) (simplicialJoinStdIso 1 0)
      ((simplicialJoinStdIso 1 0).hom_inv_id_assoc
        (simplicialJoinBifunctor.map (Prod.mkHom l (𝟙 _))))

theorem cone_01 :
    cospanConeTriangle horn₂₂.ι₀₂ ≫ coneIso.{v}.hom = triangle01 :=
  isPushout_cospanCone.inl_isoIsPushout_hom _ _ SimplicialSquareGluing.isPushout.flip

theorem cone_10 :
    cospanConeTriangle horn₂₂.ι₁₂ ≫ coneIso.{v}.hom = triangle10 :=
  isPushout_cospanCone.inr_isoIsPushout_hom _ _ SimplicialSquareGluing.isPushout.flip

theorem cocone_01 :
    spanCoconeTriangle horn₂₀.ι₀₁ ≫ coconeIso.{v}.hom = triangle01 :=
  isPushout_spanCocone.inl_isoIsPushout_hom _ _ SimplicialSquareGluing.isPushout.flip

theorem cocone_10 :
    spanCoconeTriangle horn₂₀.ι₀₂ ≫ coconeIso.{v}.hom = triangle10 :=
  isPushout_spanCocone.inr_isoIsPushout_hom _ _ SimplicialSquareGluing.isPushout.flip

theorem cone_restriction :
    simplicialJoinInr (Δ[0] : SSet.{v}) Λ[2, 2] ≫ coneIso.hom = cospan := by
  apply horn₂₂.isPushout.hom_ext
  · rw [← Category.assoc, ← (cone_faces _).2, Category.assoc, cone_01, TransposePullback.row]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle01, Category.assoc, lift_fst, lift_snd, ι₁_fst, ι₁_snd] <;> decide
  · rw [← Category.assoc, ← (cone_faces _).2, Category.assoc, cone_10, TransposePullback.column]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [triangle10, Category.assoc, lift_fst, lift_snd] <;> decide

theorem cocone_restriction :
    simplicialJoinInl Λ[2, 0] Δ[0] ≫ coconeIso.{v}.hom = span := rfl

theorem span_first : horn₂₀.ι₀₁ ≫ span.{v} = leftCylinderEndpoint 0 Δ[1] := by
  rw [span, ← Category.assoc, ← (cocone_faces _).1, Category.assoc, cocone_01]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle01, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide

theorem span_second : horn₂₀.ι₀₂ ≫ span.{v} = SSet.ι₀ := by
  rw [span, ← Category.assoc, ← (cocone_faces _).1, Category.assoc, cocone_10]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle10, Category.assoc, lift_fst, lift_snd, ι₀_fst, ι₀_snd] <;> decide

theorem cone_apex :
    simplicialJoinInl Δ[0] Λ[2, 2] ≫ coneIso.{v}.hom =
      lift (stdSimplex.δ 1) (stdSimplex.δ 1) := by
  rw [← (cone_faces horn₂₂.ι₀₂).1, Category.assoc, cone_01]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle01, Category.assoc, lift_fst, lift_snd] <;> decide

theorem cocone_apex :
    simplicialJoinInr Λ[2, 0] Δ[0] ≫ coconeIso.{v}.hom =
      lift (stdSimplex.δ 0) (stdSimplex.δ 0) := by
  rw [← (cocone_faces horn₂₀.ι₀₁).2, Category.assoc, cocone_01]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle01, Category.assoc, lift_fst, lift_snd] <;> decide

end Shapes

section General
variable {M : Type*} [Bicategory M] {B C X D : M}
    {f : B ⟶ C} {r : C ⟶ B}

/-- An absolute left lift with identity cell tests all outgoing arrows. -/
theorem identityLeft_iff (r : C ⟶ B) (d : D ⟶ C) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk d (𝟙 (d ≫ r)))) ↔
      ∀ (Z : M) (h : Z ⟶ D) (k : Z ⟶ C),
        Function.Bijective (fun β : h ≫ d ⟶ k ↦ β ▷ r) := by
  rw [isAbsKan_iff_bijective_leftFactor]
  refine forall_congr' fun Z ↦ forall_congr' fun h ↦ forall_congr' fun k ↦ ?_
  have w : leftFactor (LeftLift.mk d (𝟙 (d ≫ r))) h k =
      (Iso.homCongr (α_ h d r) (Iso.refl (k ≫ r))) ∘
        (fun β : h ≫ d ⟶ k ↦ β ▷ r) := by
    funext β
    simp [leftFactor, Iso.homCongr_apply]
    change h ◁ 𝟙 (d ≫ r) ≫ (α_ h d r).inv ≫ β ▷ r = _
    rw [whiskerLeft_id, Category.id_comp]
  rw [w]
  exact (Equiv.bijective _).of_comp_iff' _

variable (a : Bicategory.Adjunction f r)

private theorem transpose_map (b k : X ⟶ C) (β : b ⟶ k) :
    a.homEquiv₂.symm (β ▷ r) = (α_ b r f).hom ≫ b ◁ a.counit ≫ (ρ_ b).hom ≫ β := by
  rw [Bicategory.Adjunction.homEquiv₂_symm_apply]
  have h := whisker_exchange β a.counit
  rw [whiskerRight_comp, whiskerRight_id] at h
  apply (cancel_epi (α_ b r f).inv).mp
  simp only [Category.assoc] at h ⊢
  rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id_assoc]
  simpa using (congrArg (· ≫ (ρ_ k).hom) h).symm

private theorem probes (b : X ⟶ C) :
    (∀ k : X ⟶ C, Function.Bijective (fun β : b ⟶ k ↦ β ▷ r)) ↔ IsIso (b ◁ a.counit) := by
  rw [← isIso_comp_right_iff (b ◁ a.counit) (ρ_ b).hom,
    ← isIso_comp_left_iff (α_ b r f).hom, isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun k ↦ ?_
  have e := (a.homEquiv₂ (g := b ≫ r) (h := k)).symm.bijective
  rw [← e.of_comp_iff']
  simp only [Function.comp_def, transpose_map, Category.assoc]

/-- An identity-cell absolute left lift along a right adjoint is detected
by the counit at the proposed lift. -/
theorem absolute_iff (d : D ⟶ C) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk d (𝟙 (d ≫ r)))) ↔ IsIso (d ◁ a.counit) := by
  rw [identityLeft_iff]
  constructor
  · intro H
    have e := (probes a _).mp (H D (𝟙 D))
    rwa [comp_whiskerLeft, isIso_comp_left_iff, isIso_comp_right_iff, id_whiskerLeft,
      isIso_comp_left_iff, isIso_comp_right_iff] at e
  · intro H X h
    apply (probes a _).mpr
    rw [comp_whiskerLeft]
    infer_instance

end General

open scoped MonoidalCategory
variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (A : C)
    {D : C}

local notation "R" => restriction K A span
local notation "P" => diagrams K (Λ[2, 0]) A
local notation "S" => diagrams K (Δ[1] ⊗ Δ[1]) A

/-- A pushout is a colimit of a span, with the specified cocone. -/
abbrev IsPushoutCocone (d : of D ⟶ P) (s : of D ⟶ of A)
    (η : d ⟶ s ≫ constant K Λ[2, 0] A) :=
  DiagramLimits.IsColimit K Λ[2, 0] A d s η

/-- A pullback is a limit of a cospan, with the specified cone. -/
abbrev IsPullbackCone (d : of D ⟶ diagrams K Λ[2, 2] A) (s : of D ⟶ of A)
    (ρ : s ≫ constant K Λ[2, 2] A ⟶ d) :=
  DiagramLimits.IsLimit K Λ[2, 2] A d s ρ

/-- A span admits a pushout when it admits a colimit. -/
abbrev HasPushout (d : of D ⟶ P) := DiagramLimits.HasColimit K Λ[2, 0] A d

/-- A cospan admits a pullback when it admits a limit. -/
abbrev HasPullback (d : of D ⟶ diagrams K Λ[2, 2] A) := DiagramLimits.HasLimit K Λ[2, 2] A d

/-- The identity cell exhibits the square as an absolute left lift of its span. -/
@[expose] def IsPushoutFamily (d : of D ⟶ S) : Prop :=
  Nonempty (LeftLift.IsAbsKan (LeftLift.mk d (𝟙 (d ≫ R))))

theorem iff_isIso {lan : P ⟶ S} (a : Bicategory.Adjunction lan R) (d : of D ⟶ S) :
    IsPushoutFamily K A d ↔ IsIso (d ◁ a.counit) :=
  absolute_iff a d

theorem all_iff :
    (∀ (X : C) (c : of X ⟶ P), ∃ d : of X ⟶ S, d ≫ R = c ∧ IsPushoutFamily K A d) ↔
      ∃ lan : P ⟶ S, lan ≫ R = 𝟙 P ∧ IsPushoutFamily K A lan := by
  constructor
  · intro H
    exact H _ (𝟙 P)
  · rintro ⟨lan, e, H⟩ X c
    refine ⟨c ≫ lan, by rw [Strict.assoc, e, Strict.comp_id], ?_⟩
    apply (identityLeft_iff _ _).mpr
    intro Z h k
    rw [← Strict.assoc]
    exact (identityLeft_iff _ _).mp H Z (h ≫ c) k

private theorem changeSource {M : Type*} [Bicategory M] {B E : M}
    (r : B ⟶ E) (l : E ⟶ B) {g : E ⟶ E} (e : l ≫ r = g) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk l (𝟙 (l ≫ r)))) ↔
      Nonempty (LeftLift.IsAbsKan (LeftLift.mk l (eqToHom e.symm))) := by
  subst g
  rfl

/-- A pushout square over the identity family supplies the adjunction.
The unit is the identity transported along the restriction equality. -/
theorem exists_adjunction
    (H : ∀ (X : C) (c : of X ⟶ P), ∃ d : of X ⟶ S, d ≫ R = c ∧ IsPushoutFamily K A d) :
    ∃ (lan : P ⟶ S) (e : lan ≫ R = 𝟙 P) (a : Bicategory.Adjunction lan R),
      a.unit = eqToHom e.symm ∧ ∀ (X : C) (d : of X ⟶ S),
        IsPushoutFamily K A d ↔ IsIso (d ◁ a.counit) := by
  obtain ⟨lan, e, h⟩ := (all_iff K A).mp H
  obtain ⟨a, t⟩ := (AbsoluteLiftingAdjunction.unit_iff_isAbsoluteLeftLift
    (f := lan) (r := R) (eqToHom e.symm)).mpr ((changeSource R lan e).mp h)
  exact ⟨lan, e, a, t, fun _ d ↦ iff_isIso K A a d⟩

private theorem changeRight {M : Type*} [Bicategory M] {B E : M}
    (r : B ⟶ E) (l : E ⟶ B) {g : E ⟶ E} (e : l ≫ r = g)
    (H : Nonempty (RightLift.IsAbsKan (RightLift.mk l (eqToHom e)))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk l (𝟙 (l ≫ r)))) := by
  subst g
  exact H

/-- From colimits of span shape as defined by the diagonal, obtain
pushout squares of all families of spans with the specified restriction. -/
theorem pushouts (h : HasColimitsOfShape K Λ[2, 0] A) :
    ∀ (X : C) (c : of X ⟶ P), ∃ d : of X ⟶ S, d ≫ R = c ∧ IsPushoutFamily K A d := by
  obtain ⟨s⟩ := ConeAdjunction.cocone K A coconeIso h
  apply (all_iff K A).mpr
  exact ⟨s.left, s.isSection, (changeSource R _ s.isSection).mpr
    ((AbsoluteLiftingAdjunction.unit_iff_isAbsoluteLeftLift
      (f := s.left) (r := R) (eqToHom s.isSection.symm)).mp ⟨s.adjunction, s.unit_eq⟩)⟩

local notation "Q" => diagrams K (Λ[2, 2]) A
local notation "U" => restriction K A cospan

/-- From limits of cospan shape as defined by the diagonal, obtain
pullback squares of all families of cospans with the specified restriction. -/
theorem pullbacks (h : HasLimitsOfShape K Λ[2, 2] A) :
    ∀ (X : C) (c : of X ⟶ Q), ∃ d : of X ⟶ S, d ≫ U = c ∧ IsPullbackFamily K A d := by
  have t := ConeAdjunction.cone K A coneIso h
  rw [cone_restriction] at t
  obtain ⟨s⟩ := t
  apply (PullbackUnit.all_iff K A).mpr
  exact ⟨s.right, s.isSection, changeRight U _ s.isSection
    ((AbsoluteLiftingAdjunction.counit_iff_isAbsoluteRightLift
      (f := U) (r := s.right) (eqToHom s.isSection)).mp ⟨s.adjunction, s.counit_eq⟩)⟩

/-- The counit test starting with the adjoint of the diagonal. -/
theorem counit_test (h : HasColimitsOfShape K Λ[2, 0] A) :
    ∃ (lan : P ⟶ S) (e : lan ≫ R = 𝟙 P) (a : Bicategory.Adjunction lan R),
      a.unit = eqToHom e.symm ∧ ∀ (X : C) (d : of X ⟶ S),
        IsPushoutFamily K A d ↔ IsIso (d ◁ a.counit) :=
  exists_adjunction K A (pushouts K A h)

/-- The unit test starting with the adjoint of the diagonal. -/
theorem unit_test (h : HasLimitsOfShape K Λ[2, 2] A) :
    ∃ (ran : Q ⟶ S) (e : ran ≫ U = 𝟙 Q) (a : Bicategory.Adjunction U ran),
      a.counit = eqToHom e ∧ ∀ (X : C) (d : of X ⟶ S),
        IsPullbackFamily K A d ↔ IsIso (d ◁ a.unit) :=
  PullbackUnit.exists_adjunction K A (pullbacks K A h)

end
end LeanFormalizations.InfinityCosmos.PushoutCounit
