module

public import RiehlVerity.InfinityCosmos.DiscreteDiagramProducts
public import RiehlVerity.InfinityCosmos.SpanGluing
public import RiehlVerity.InfinityCosmos.InitialElementCriterion
import RiehlVerity.InfinityCosmos.PullbackWeakUniversalProperty
import RiehlVerity.InfinityCosmos.ArrowEndpointPair
import RiehlVerity.InfinityCosmos.MinimalAdjunction
import LeanFormalizations.InfinityCosmos.ArrowWeakUniversalProperty

/-!
# Binary products from pullbacks and a terminal element

[Elements, Exercise 4.3.vii](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=132).
Forgetting the apex of a cospan has a right adjoint given by inserting
a terminal apex. Compose with the cospan diagonal and identify the
composite with the binary diagonal. To construct the unit, lift the two
squares with identity source components and the unique maps to the common
apex. The two lifts agree at their targets by terminality. Joint detection
of isomorphisms suffices for the two zigzags.

Mathlib [whiskerings](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean)
by Yuma Mizuno (copyright 2021 Yuma Mizuno),
[adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno),
[arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean)
by Markus Himmel (copyright 2020 Markus Himmel),
[horns](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean)
by Joël Riou and Nick Ward (copyright 2025 Joël Riou), and
[pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits Bicategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.TerminalApex

open HomotopyTwoCategory DiscreteDiagramProducts DiagramLimits

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (A : C) {X T : C}

local notation "P" => K.cotensor (weight (ULift Bool)) A
local notation "I" => K.cotensor Δ[1] A
local notation "R" => K.cotensor Λ[2, 2] A
local notation "p₀" => SimplicialCotensor.intervalEndpoint (I) 0
local notation "p₁" => SimplicialCotensor.intervalEndpoint (I) 1
local notation "L" => SimplicialCotensor.restrict (R) (I) horn₂₂.ι₀₂
local notation "M" => SimplicialCotensor.restrict (R) (I) horn₂₂.ι₁₂
local notation "q" => proj K (ULift Bool) A

/-- Retain just the two sources. -/
def sources : (R).obj ⟶ (P).obj :=
  (coords K (ULift.{v} Bool) A _).symm fun i ↦ if i.down then M ≫ p₀ else L ≫ p₀

theorem sources_proj (i : ULift.{v} Bool) :
    sources K A ≫ q i = if i.down then M ≫ p₀ else L ≫ p₀ := by
  rw [← coords_apply, sources, Equiv.apply_symm_apply]

theorem diagonal : (R).diagonal ≫ sources K A = (P).diagonal := by
  apply (coords K (ULift.{v} Bool) A _).injective
  funext i
  rw [coords_apply, coords_apply, diagonal_proj, Category.assoc, sources_proj]
  have e (f : Δ[1] ⟶ (Λ[2, 2] : SSet.{v})) :
      (R).diagonal ≫ (R).restrict (I) f ≫ p₀ = 𝟙 A := by
    unfold SimplicialCotensor.diagonal SimplicialCotensor.intervalEndpoint
    erw [← SimplicialCotensor.restrict_comp, ← SimplicialCotensor.restrict_comp,
      SemiCartesianMonoidalCategory.isTerminalTensorUnit.hom_ext
        ((SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ f) ≫
          SemiCartesianMonoidalCategory.toUnit _) (𝟙 _),
      SimplicialCotensor.restrict_id]
    rfl
  split <;> exact e _

variable {A} (hT : IsTerminal T) (t : T ⟶ A) (ht : IsTerminalElement hT (ofHom t))

include K ht in
private theorem unique (f g : of X ⟶ of A) (hg : g = ofHom (hT.from X) ≫ ofHom t) :
    Nonempty (Unique (f ⟶ g)) := by
  obtain ⟨a⟩ := ht
  rw [hg]
  let := terminalTwoCellUnique K hT X (f ≫ ofHom (hT.from A)) (ofHom (hT.from X))
  exact ⟨a.homEquiv₂.symm.unique⟩

include ht in
private theorem leg (x : X ⟶ A) :
    ∃ f : X ⟶ (I).obj, f ≫ p₀ = x ∧ f ≫ p₁ = hT.from X ≫ t := by
  obtain ⟨u⟩ := unique K hT t ht (ofHom x) _ rfl
  obtain ⟨f, hf⟩ := exists_genericArrowPasting_obj K X A u.default
  exact ⟨f, congrArg Arrow.left hf, congrArg Arrow.right hf⟩

include ht in
/-- A section with constant terminal apex and prescribed sources. -/
theorem section_exists :
    ∃ s : (P).obj ⟶ (R).obj, s ≫ sources K A = 𝟙 _ ∧
      s ≫ L ≫ p₁ = hT.from _ ≫ t := by
  obtain ⟨l, l₀, l₁⟩ := leg K hT t ht (q ⟨false⟩)
  obtain ⟨r, r₀, r₁⟩ := leg K hT t ht (q ⟨true⟩)
  let sq := SpanGluing.cospan K A
  have h := l₁.trans r₁.symm
  refine ⟨sq.lift l r h, ?_, by rw [← Category.assoc, sq.lift_fst, l₁]⟩
  apply (coords K (ULift.{v} Bool) A _).injective
  funext i
  rw [coords_apply, coords_apply, Category.id_comp, Category.assoc, sources_proj]
  rcases i with ⟨_ | _⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₀) (sq.lift_fst l r h)).trans l₀)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₀) (sq.lift_snd l r h)).trans r₀)


local notation "d" => ofHom p₀
local notation "c" => ofHom p₁
local notation "l" => ofHom L
local notation "r" => ofHom M
local notation "F" => ofHom (sources K A)

include ht in
private theorem liftLeg (f g : of X ⟶ of (I).obj)
    (h : f ≫ d = g ≫ d) (e : g ≫ c = ofHom (hT.from X) ≫ ofHom t) :
    ∃ a : f ⟶ g, a ▷ d = eqToHom h := by
  obtain ⟨u⟩ := unique K hT t ht (f ≫ c) _ e
  obtain ⟨w⟩ := unique K hT t ht (f ≫ d) _ e
  obtain ⟨a, ha, _⟩ := exists_genericArrowPasting_lift K X A (f := f) (g := g)
    (eqToHom h) u.default ((w.uniq _).trans (w.uniq _).symm)
  exact ⟨a, ha⟩

private theorem apex (x : of X ⟶ of (R).obj) :
    (x ≫ l) ≫ c = (x ≫ r) ≫ c := by
  rw [Strict.assoc, Strict.assoc, show l ≫ c = r ≫ c from (SpanGluing.cospan K A).w]

private theorem source_component (i : ULift.{v} Bool) :
    F ≫ ofHom (q i) = (if i.down then r else l) ≫ d := by
  rcases i with ⟨_ | _⟩ <;> exact sources_proj K A _

private theorem source_eq (x y : of X ⟶ of (R).obj) (e : x ≫ F = y ≫ F)
    (i : ULift.{v} Bool) :
    (x ≫ (if i.down then r else l)) ≫ d = (y ≫ (if i.down then r else l)) ≫ d := by
  have w := congrArg (fun z : of X ⟶ of (P).obj ↦ z ≫ ofHom (q i)) e
  rw [Strict.assoc, Strict.assoc, source_component K] at w
  rwa [Strict.assoc, Strict.assoc]

include ht in
private theorem liftPair (x y : of X ⟶ of (R).obj) (e : x ≫ F = y ≫ F)
    (k : (y ≫ l) ≫ c = ofHom (hT.from X) ≫ ofHom t) :
    ∃ a : x ⟶ y, IsIso (a ▷ l ▷ d) ∧ IsIso (a ▷ r ▷ d) := by
  obtain ⟨a, ha⟩ := liftLeg K hT t ht (x ≫ l) (y ≫ l) (source_eq K x y e ⟨false⟩) k
  obtain ⟨b, hb⟩ := liftLeg K hT t ht (x ≫ r) (y ≫ r) (source_eq K x y e ⟨true⟩)
    ((apex K y).symm.trans k)
  have w : Arrow.mk (a ▷ c) = Arrow.mk (b ▷ c) := by
    obtain ⟨u⟩ := unique K hT t ht ((x ≫ l) ≫ c) _ k
    exact (Arrow.mk_eq_mk_iff _ _).mpr
      ⟨apex K x, apex K y, (u.uniq _).trans (u.uniq _).symm⟩
  obtain ⟨z, hz, hz'⟩ := pullback_twoCellInduction K (SpanGluing.cospan K A)
    (K.isofibration_intervalEndpoint A 1) (x := x) (y := y) a b w
  exact ⟨z, by rw [hz, ha]; infer_instance, by rw [hz', hb]; infer_instance⟩


private theorem sourcesIso {x y : of X ⟶ of (R).obj} (a : x ⟶ y)
    [IsIso (a ▷ l ▷ d)] [IsIso (a ▷ r ▷ d)] : IsIso (a ▷ F) := by
  have h (i : ULift.{v} Bool) : IsIso (a ▷ F ▷ ofHom (q i)) := by
    have : IsIso (a ▷ (F ≫ ofHom (q i))) := by
      rw [source_component K]
      rcases i with ⟨_ | _⟩
      · change IsIso (a ▷ (l ≫ d))
        rw [whiskerRight_comp]
        infer_instance
      · change IsIso (a ▷ (r ≫ d))
        rw [whiskerRight_comp]
        infer_instance
    rw [whiskerRight_comp_symm]
    infer_instance
  let b := (cells K (ULift Bool) A X (y ≫ F) (x ≫ F)).symm
    (fun i ↦ inv (a ▷ F ▷ ofHom (q i)))
  have hb (i : ULift.{v} Bool) : b ▷ ofHom (q i) = inv (a ▷ F ▷ ofHom (q i)) :=
    congrFun ((cells K (ULift Bool) A X _ _).apply_symm_apply _) i
  refine ⟨b, ?_, ?_⟩
  · apply (cells K (ULift Bool) A X _ _).injective
    funext i
    change (a ▷ F ≫ b) ▷ ofHom (q i) = (𝟙 _) ▷ ofHom (q i)
    rw [comp_whiskerRight, hb, IsIso.hom_inv_id, id_whiskerRight]
  · apply (cells K (ULift Bool) A X _ _).injective
    funext i
    change (b ≫ a ▷ F) ▷ ofHom (q i) = (𝟙 _) ▷ ofHom (q i)
    rw [comp_whiskerRight, hb, IsIso.inv_hom_id, id_whiskerRight]


include K ht in
private theorem terminalIso {x y : of X ⟶ of A} (a : x ⟶ y)
    (hx : x = ofHom (hT.from X) ≫ ofHom t)
    (hy : y = ofHom (hT.from X) ≫ ofHom t) : IsIso a := by
  obtain ⟨u⟩ := unique K hT t ht x y hy
  rw [Subsingleton.elim a (eqToHom (hx.trans hy.symm))]
  infer_instance

include ht in
private theorem pairIso {x y : of X ⟶ of (R).obj} (a : x ⟶ y)
    [IsIso (a ▷ l ▷ d)] [IsIso (a ▷ r ▷ d)]
    (hx : (x ≫ l) ≫ c = ofHom (hT.from X) ≫ ofHom t)
    (hy : (y ≫ l) ≫ c = ofHom (hT.from X) ≫ ofHom t) : IsIso a := by
  have hl := isIso_of_genericArrowPasting_endpoints K X A (a ▷ l) (by infer_instance)
    (terminalIso K hT t ht _ hx hy)
  have hr := isIso_of_genericArrowPasting_endpoints K X A (a ▷ r) (by infer_instance)
    (terminalIso K hT t ht _ ((apex K x).symm.trans hx) ((apex K y).symm.trans hy))
  exact pullback_twoCellConservativity K (SpanGluing.cospan K A)
    (K.isofibration_intervalEndpoint A 1) a

include ht in
/-- Every such section is right adjoint to the forgetful map. -/
theorem adjunction (s : (P).obj ⟶ (R).obj) (e : s ≫ sources K A = 𝟙 _)
    (k : s ≫ L ≫ p₁ = hT.from _ ≫ t) :
    Nonempty (Bicategory.Adjunction (F) (ofHom s)) := by
  let g := ofHom s
  have eq : g ≫ F = 𝟙 _ := e
  have term : (g ≫ l) ≫ c = ofHom (hT.from _) ≫ ofHom t :=
    (Category.assoc s _ _).trans k
  obtain ⟨η, h₁, h₂⟩ := liftPair K hT t ht (𝟙 _) (F ≫ g)
    (by rw [Strict.id_comp, Strict.assoc, eq, Strict.comp_id]) (by
      rw [Strict.assoc, Strict.assoc, ← Strict.assoc g, term,
        ← Strict.assoc, show F ≫ ofHom (hT.from (P).obj) = ofHom (hT.from (R).obj) from hT.hom_ext _ _])
  have hF := sourcesIso K η
  have hg : IsIso (g ◁ η) := by
    have a (j : of (R).obj ⟶ of (I).obj) [IsIso (η ▷ j ▷ d)] :
        IsIso ((g ◁ η) ▷ j ▷ d) := by
      rw [whisker_assoc, comp_whiskerRight, comp_whiskerRight, whisker_assoc]
      infer_instance
    have := a l
    have := a r
    apply pairIso K hT t ht
    · rwa [Strict.comp_id]
    · rwa [← Strict.assoc g (F), eq, Strict.id_comp]
  apply (MinimalAdjunction.nonempty_adjunction_iff _ _).mpr
  exact ⟨η, eqToHom eq, by unfold leftZigzag bicategoricalComp; infer_instance,
    by unfold rightZigzag bicategoricalComp; infer_instance⟩

include ht in
/-- The right adjoint first forms the terminal cospan, then takes its limit. -/
theorem productAdjunction {s : (P).obj ⟶ (R).obj} (e : s ≫ sources K A = 𝟙 _)
    (k : s ≫ L ≫ p₁ = hT.from _ ≫ t)
    {b : diagrams K Λ[2, 2] A ⟶ of A}
    (a : Bicategory.Adjunction (constant K Λ[2, 2] A) b) :
    Nonempty (Bicategory.Adjunction (constant K (weight (ULift.{v} Bool)) A)
      (ofHom s ≫ b)) := by
  have w : constant K Λ[2, 2] A ≫ F = constant K (weight (ULift.{v} Bool)) A :=
    diagonal K A
  rw [← w]
  exact ⟨a.comp (adjunction K hT t ht s e k).some⟩

include ht in
/-- Elements 4.3.vii for any ∞-cosmos. -/
theorem binaryProducts (h : HasLimitsOfShape K Λ[2, 2] A) :
    HasLimitsOfShape K (weight (ULift.{v} Bool)) A := by
  obtain ⟨b, ⟨a⟩⟩ := h
  obtain ⟨s, e, k⟩ := section_exists K hT t ht
  exact ⟨ofHom s ≫ b, productAdjunction K hT t ht e k a⟩

end
end LeanFormalizations.InfinityCosmos.TerminalApex
