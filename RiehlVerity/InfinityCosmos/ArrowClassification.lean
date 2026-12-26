module

public import RiehlVerity.InfinityCosmos.ArrowWeakUniversalProperty
public import RiehlVerity.Quasicategories.SmotheringFibers

/-!
# Classification by the generic arrow

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.2.6, pp. 70–71](https://math.jhu.edu/~eriehl/elements.pdf#page=84).
For any objects `X` and `A` of an ∞-cosmos, the maps from `X` to the chosen interval cotensor
of `A`, modulo fibered isomorphism, are in bijection with the natural transformations with domain
`X` and codomain `A`. A natural transformation includes its source and target 1-cells. An arbitrary
isomorphism of representatives can induce a square with nonidentity sides. A fibered isomorphism
has transported identities on both sides, so its pastings are equal as arrow objects.

The proof uses Mathlib's
[arrow objects and square projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L87),
[commutativity of squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L108-L113),
and [equality of arrows and projections of transported identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L128-L143)
by Markus Himmel (copyright (c) 2020 Markus Himmel). The
[bicategorical whiskerings](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L63-L67)
are by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno). The
[equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).

The [strict fibers and inclusion functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/FiberedCategory/Fiber.lean#L35-L53)
and the [transport formula for a morphism lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/FiberedCategory/HomLift.lean#L78-L90)
are by Calle Sönne and Paul Lezeau (copyright (c) 2024 Calle Sönne). The
[action of functors on isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L481-L487)
is by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison). The
[equivalence induced by a bijection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L817-L825)
is by Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory SimplicialCategory SSet
open scoped Bicategory Simplicial

universe u v

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable (K : InfinityCosmos C) (X A : C)

local notation "T" => K.cotensor Δ[1] A
local notation "F" => SimplicialCotensor.genericArrowPasting T X
local notation "p₀" => ofHom (SimplicialCotensor.intervalEndpoint T 0)
local notation "p₁" => ofHom (SimplicialCotensor.intervalEndpoint T 1)
local notation "κ" => SimplicialCotensor.genericArrow T

/-- Two maps into the chosen interval cotensor are fibered isomorphic if there is an invertible
2-cell between them whose right whiskerings along the endpoint restrictions are transported
identities. -/
def ArrowFiberedIso (f g : of X ⟶ of (T).obj) : Prop :=
  ∃ (e : f ≅ g) (h₀ : f ≫ p₀ = g ≫ p₀) (h₁ : f ≫ p₁ = g ≫ p₁),
    e.hom ▷ p₀ = eqToHom h₀ ∧ e.hom ▷ p₁ = eqToHom h₁

/-- Two maps into the chosen interval cotensor are fibered isomorphic exactly when their
pastings with the generic arrow are equal as objects of the arrow category. -/
theorem arrowFiberedIso_iff_genericArrowPasting_obj_eq {f g : of X ⟶ of (T).obj} :
    ArrowFiberedIso K X A f g ↔ (F).obj f = (F).obj g := by
  constructor
  · rintro ⟨e, h₀, h₁, he₀, he₁⟩
    have hSquare := ((F).map e.hom).w
    change (e.hom ▷ p₀) ≫ (g ◁ κ) = (f ◁ κ) ≫ (e.hom ▷ p₁) at hSquare
    rw [he₀, he₁] at hSquare
    change Arrow.mk (f ◁ κ) = Arrow.mk (g ◁ κ)
    refine (Arrow.mk_eq_mk_iff _ _).mpr ⟨h₀, h₁, ?_⟩
    calc
      f ◁ κ = ((f ◁ κ) ≫ eqToHom h₁) ≫ eqToHom h₁.symm := by simp
      _ = _ := by rw [← hSquare, Category.assoc]
  · intro h
    let a : (F).Fiber ((F).obj g) := ⟨f, h⟩
    let b : (F).Fiber ((F).obj g) := ⟨g, rfl⟩
    obtain ⟨i⟩ := (K.genericArrowPasting_isSmothering X A).fiber_nonempty_iso a b
    let e : f ≅ g := Functor.Fiber.fiberInclusion.mapIso i
    have hLift : (F).map e.hom = eqToHom a.2 ≫ 𝟙 ((F).obj g) ≫ eqToHom b.2.symm :=
      IsHomLift.fac' F (𝟙 ((F).obj g)) (Functor.Fiber.fiberInclusion.map i.hom)
    have he : (F).map e.hom = eqToHom h := by
      rw [hLift]
      simp
    refine ⟨e, congrArg Arrow.left h, congrArg Arrow.right h, ?_, ?_⟩
    · exact (congrArg Arrow.Hom.left he).trans (Arrow.eqToHom_left h)
    · exact (congrArg Arrow.Hom.right he).trans (Arrow.eqToHom_right h)

/-- The equivalence relation of fibered isomorphism on maps into the chosen interval cotensor. -/
def arrowFiberedIsoSetoid : Setoid (of X ⟶ of (T).obj) where
  r := ArrowFiberedIso K X A
  iseqv := by
    let h {f g : of X ⟶ of (T).obj} :=
      arrowFiberedIso_iff_genericArrowPasting_obj_eq K X A (f := f) (g := g)
    exact ⟨fun _ => h.mpr rfl, fun hfg => h.mpr (h.mp hfg).symm,
      fun hfg hgh => h.mpr ((h.mp hfg).trans (h.mp hgh))⟩

/-- Pasting with the generic arrow bijects fibered isomorphism classes of maps from `X` to
the chosen interval cotensor of `A` with natural transformations from `X` to `A`. -/
noncomputable def arrowClassification :
    Quotient (arrowFiberedIsoSetoid K X A) ≃ Arrow (of X ⟶ of A) := by
  refine Equiv.ofBijective (Quotient.lift (F).obj
    (fun _ _ h => (arrowFiberedIso_iff_genericArrowPasting_obj_eq K X A).mp h)) ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro f g h
    exact Quotient.sound ((arrowFiberedIso_iff_genericArrowPasting_obj_eq K X A).mpr h)
  · intro α
    obtain ⟨f, hf⟩ := (K.genericArrowPasting_isSmothering X A).surjective α
    exact ⟨Quotient.mk _ f, hf⟩

/-- On a representative, the classification is the actual generic-arrow pasting. -/
@[simp] theorem arrowClassification_mk (f : of X ⟶ of (T).obj) :
    arrowClassification K X A (Quotient.mk (arrowFiberedIsoSetoid K X A) f) = (F).obj f := rfl

end LeanFormalizations.InfinityCosmos
