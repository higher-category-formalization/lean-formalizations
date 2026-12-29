module

public import RiehlVerity.InfinityCosmos.RightCommaClassification
public import RiehlVerity.InfinityCosmos.LeftCommaClassification
import Mathlib.CategoryTheory.Yoneda

/-!
# Transformations and maps of the corresponding representations

[Elements Corollary 3.5.11, p. 90](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=104)
and [Exercise 3.6.ii, p. 100](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=114).
The right correspondence is covariant and the left one contravariant.
We test equivalence on every realization of the class. The absolute
lifting criteria specialize to ordinary composition after removing
unitors. Testing the identity probe suffices to recover invertibility.

Mathlib [whiskering and unitors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean)
by Yuma Mizuno (copyright 2021),
[hom equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright 2017 Kim Morrison),
[Yoneda](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Yoneda.lean)
by Kim Morrison (copyright 2017) and
[cancellation of bijections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Basic.lean)
by Johannes Hölzl and Mario Carneiro (copyright 2016 Johannes Hölzl).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Bicategory Limits SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.RepresentationMaps

open HomotopyTwoCategory AbsoluteLifting

noncomputable section

section

variable {L : Type*} [Bicategory L] {X Y Z : L}
    {f g : Y ⟶ Z} (α : f ⟶ g) (h : X ⟶ Y) (k : X ⟶ Z)

private theorem right_factor (β : k ⟶ h ≫ f) :
    rightFactor (RightLift.mk f ((ρ_ f).hom ≫ α)) h k β =
      (ρ_ k).hom ≫ β ≫ h ◁ α := by
  rw [rightFactor, RightLift.whisker_counit]
  change β ▷ 𝟙 Z ≫ (α_ h f (𝟙 Z)).hom ≫ h ◁ ((ρ_ f).hom ≫ α) = _
  rw [whiskerLeft_comp, whiskerLeft_rightUnitor, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, rightUnitor_naturality, Category.assoc]

private theorem left_factor (β : h ≫ g ⟶ k) :
    leftFactor (LeftLift.mk g (α ≫ (ρ_ g).inv)) h k β =
      (h ◁ α ≫ β) ≫ (ρ_ k).inv := by
  rw [leftFactor, LeftLift.whisker_unit]
  change (h ◁ (α ≫ (ρ_ g).inv) ≫ (α_ h g (𝟙 Z)).inv) ≫ β ▷ 𝟙 Z = _
  rw [whiskerLeft_comp, whiskerLeft_rightUnitor_inv, Category.assoc, Category.assoc,
    Category.assoc, Iso.hom_inv_id_assoc, ← rightUnitor_inv_naturality,
    Category.assoc]

private theorem probes :
    (∀ (W : L) (x : W ⟶ Y), IsIso (x ◁ α)) ↔ IsIso α := by
  constructor
  · intro H
    have := H Y (𝟙 Y)
    rw [id_whiskerLeft_symm α]
    infer_instance
  · intro _ W x
    infer_instance

/-- Through an identity, the absolute right lifting property detects isomorphisms. -/
theorem right_iff :
    Nonempty (RightLift.IsAbsKan (RightLift.mk f ((ρ_ f).hom ≫ α))) ↔ IsIso α := by
  rw [isAbsKan_iff_bijective_rightFactor, ← probes]
  refine forall_congr' fun W ↦ forall_congr' fun x ↦ ?_
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun b ↦ ?_
  rw [funext (right_factor α x b)]
  exact Function.Bijective.of_comp_iff' ((ρ_ b).symm.homFromEquiv (Z := x ≫ g)).bijective
    (fun β : b ⟶ x ≫ f ↦ β ≫ x ◁ α)

/-- The dual criterion uses precomposition by the cell at each probe. -/
theorem left_iff :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk g (α ≫ (ρ_ g).inv))) ↔ IsIso α := by
  rw [isAbsKan_iff_bijective_leftFactor, ← probes]
  refine forall_congr' fun W ↦ forall_congr' fun x ↦ ?_
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun b ↦ ?_
  rw [funext (left_factor α x b)]
  exact Function.Bijective.of_comp_iff' ((ρ_ b).symm.homToEquiv (Z := x ≫ f)).bijective
    (fun β : x ≫ g ⟶ b ↦ x ◁ α ≫ β)

end

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B : D}
    (K : InfinityCosmos D) (f g : A ⟶ B)

local notation "R₀" => ofHom (commaP0 K (𝟙 B) f)
local notation "R₁" => ofHom (commaP1 K (𝟙 B) f)
local notation "L₀" => ofHom (commaP0 K g (𝟙 B))
local notation "L₁" => ofHom (commaP1 K g (𝟙 B))

/-- Corollary 3.5.11, covariant correspondence over A × B. -/
@[expose] def right : (ofHom f ⟶ ofHom g) ≃ Quotient (commaFiberedIsoSetoid K (𝟙 B) g R₀ R₁) :=
  (ρ_ (ofHom f)).symm.homFromEquiv.trans (rightCommaClassification K (𝟙 B) g f)

/-- Corollary 3.5.11, contravariant correspondence over B × A. -/
@[expose] def left : (ofHom f ⟶ ofHom g) ≃ Quotient (commaFiberedIsoSetoid K f (𝟙 B) L₀ L₁) :=
  (ρ_ (ofHom g)).symm.homToEquiv.trans (leftCommaClassification K (𝟙 B) f g)

variable (α : ofHom f ⟶ ofHom g)

/-- Paste the transformation after the universal comma cell for f. -/
theorem right_pasting (r : CommaMap K (𝟙 B) g R₀ R₁) :
    right K f g α = Quotient.mk _ r ↔
      commaPastedCell K (𝟙 B) g R₀ R₁ r = commaCell K (𝟙 B) f ≫ R₁ ◁ α := by
  refine (rightCommaClassification_eq_mk_iff K (𝟙 B) g f ((ρ_ (ofHom f)).hom ≫ α) r).trans ?_
  refine iff_of_eq (congrArg (fun z ↦ commaPastedCell K (𝟙 B) g R₀ R₁ r = z) ?_)
  refine (right_factor α R₁ R₀ (rightRepresentationCell K f)).trans ?_
  erw [rightRepresentationCell, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- Paste the transformation before the universal comma cell for g. -/
theorem left_pasting (l : CommaMap K f (𝟙 B) L₀ L₁) :
    left K f g α = Quotient.mk _ l ↔
      commaPastedCell K f (𝟙 B) L₀ L₁ l = L₀ ◁ α ≫ commaCell K g (𝟙 B) := by
  refine (leftCommaClassification_eq_mk_iff K (𝟙 B) f g (α ≫ (ρ_ (ofHom g)).inv) l).trans ?_
  refine iff_of_eq (congrArg (fun z ↦ commaPastedCell K f (𝟙 B) L₀ L₁ l = z) ?_)
  refine (left_factor α L₀ L₁ (leftRepresentationCell K g)).trans ?_
  erw [leftRepresentationCell, Category.assoc, Category.assoc, Iso.hom_inv_id]
  exact congrArg (L₀ ◁ α ≫ ·) (Category.comp_id _)

/-- Exercise 3.6.ii (i) iff (ii), for the specified representative. -/
theorem isIso_iff_right (r : CommaMap K (𝟙 B) g R₀ R₁)
    (hr : right K f g α = Quotient.mk _ r) :
    IsIso α ↔ ∃ e : Bicategory.Equivalence (of (rightRepresentation K f))
        (of (rightRepresentation K g)),
      e.hom = ofHom (rightLiftingCommaSliceHomOfRealization K (𝟙 B) g f r) :=
  (right_iff α).symm.trans
    (isAbsKan_iff_rightCommaEquivalence K (𝟙 B) g f ((ρ_ (ofHom f)).hom ≫ α) r hr)

/-- Exercise 3.6.ii (i) iff (iii), in the opposite direction on the left. -/
theorem isIso_iff_left (l : CommaMap K f (𝟙 B) L₀ L₁)
    (hl : left K f g α = Quotient.mk _ l) :
    IsIso α ↔ ∃ e : Bicategory.Equivalence (of (leftRepresentation K g))
        (of (leftRepresentation K f)),
      e.hom = ofHom (leftLiftingCommaSliceHomOfRealization K (𝟙 B) f g l) :=
  (left_iff α).symm.trans
    (isAbsKan_iff_leftCommaEquivalence K (𝟙 B) f g (α ≫ (ρ_ (ofHom g)).inv) l hl)

end

end LeanFormalizations.InfinityCosmos.RepresentationMaps
