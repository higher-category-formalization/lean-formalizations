module

public import RiehlVerity.InfinityCosmos.GenericArrowComparison
public import LeanFormalizations.Quasicategories.ArrowHomotopySmothering

/-!
# The weak universal property of the arrow ∞-category

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.2.5(i)–(iii)](https://math.jhu.edu/~eriehl/elements.pdf#page=83).
In the homotopy 2-category of any ∞-cosmos, pasting with the generic arrow of
the chosen interval cotensor gives a smothering functor. Its three properties
give 1-cell induction, 2-cell induction with fixed sides, and 2-cell
conservativity. The proof transports the simplicial arrow comparison along
strict category isomorphisms to obtain surjectivity on objects.

The proof uses Mathlib's
[arrow objects and square projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L87),
[square constructor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L162-L169),
[isomorphisms of squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L206-L209),
and [functor on arrow categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L389)
by Markus Himmel (copyright (c) 2020 Markus Himmel). The
[bicategorical whiskerings](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L63-L67)
are by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).

The [homotopy-category functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L606-L613)
is by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro
and Emily Riehl). The
[composition of functors in Cat](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L352-L357)
and [object functor and equivalence induced by an isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L363-L381)
are by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).
The [equivalence induced by an isomorphism of types](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Types/Basic.lean#L396-L402)
is by Stephen Morgan, Kim Morrison, Johannes Hölzl and Dagur Asgeirsson
(copyright (c) 2017 Kim Morrison). The
[surjectivity of equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L177-L181)
is by Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation).

The [composition and cancellation of fullness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L357-L362)
are by Kim Morrison (copyright (c) 2018 Kim Morrison). The
[reflection of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L32-L45)
and its [composition and cancellation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L60-L73)
are by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta).
The [composition of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L130-L136),
[action of functors on isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L481-L487),
and [associativity of functor composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Category.lean#L195-L196)
are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories Quasicategories.ArrowHomotopyComparison

private theorem mapArrow_obj_injective {D E : Cat} (e : D ≅ E) :
    Function.Injective e.hom.toFunctor.mapArrow.obj := by
  have hComp : e.hom.toFunctor ⋙ e.inv.toFunctor = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor e.hom_inv_id
  have hLeftInverse :
      Function.LeftInverse e.inv.toFunctor.mapArrow.obj e.hom.toFunctor.mapArrow.obj := by
    intro a
    change (e.hom.toFunctor ⋙ e.inv.toFunctor).mapArrow.obj a = a
    rw [hComp]
    exact Arrow.mk_eq a
  exact hLeftInverse.injective

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable (K : InfinityCosmos C) (X A : C)

local notation "κ" => SimplicialCotensor.genericArrow (K.cotensor Δ[1] A)
local notation "p₀" => ofHom (SimplicialCotensor.intervalEndpoint (K.cotensor Δ[1] A) 0)
local notation "p₁" => ofHom (SimplicialCotensor.intervalEndpoint (K.cotensor Δ[1] A) 1)

/-- Pasting with the generic arrow of the chosen interval cotensor is smothering. -/
theorem genericArrowPasting_isSmothering :
    IsSmothering ((K.cotensor Δ[1] A).genericArrowPasting X) := by
  let T := K.cotensor Δ[1] A
  let F := T.genericArrowPasting X
  let H := (homFunctor X A).mapArrow
  let sourceIso := homFunctorIso X T.obj ≪≫ SSet.hoFunctor.mapIso (T.homIso X)
  have hSource : sourceIso.hom.toFunctor =
      homFunctor X T.obj ⋙ mapHomotopyCategory (T.homIso X).hom := by
    simp only [sourceIso, Iso.trans_hom, Cat.comp_eq_comp, homFunctorIso_hom, Functor.mapIso_hom,
      SSet.hoFunctor_map]
    rfl
  have hComp : F ⋙ H = sourceIso.hom.toFunctor ⋙ comparison (sHom X A) := by
    rw [hSource, Functor.assoc]
    exact K.genericArrowPasting_comp_mapArrow X A
  have := K.functorSpaceQuasicategory X A
  have hComparison := comparison_isSmothering (sHom X A)
  have : sourceIso.hom.toFunctor.IsEquivalence :=
    (Cat.equivOfIso sourceIso).isEquivalence_functor
  have := hComparison.full
  have := hComparison.reflectsIsomorphisms
  refine { surjective := ?_, full := ?_, reflectsIsomorphisms := ?_ }
  · have hSurjective : Function.Surjective (F ⋙ H).obj := by
      rw [hComp]
      exact hComparison.surjective.comp (Cat.objects.mapIso sourceIso).toEquiv.surjective
    intro a
    obtain ⟨f, hf⟩ := hSurjective (H.obj a)
    exact ⟨f, mapArrow_obj_injective (homFunctorIso X A) hf⟩
  · have : (F ⋙ H).Full := by
      rw [hComp]
      infer_instance
    exact Functor.Full.of_comp_faithful F H
  · have : (F ⋙ H).ReflectsIsomorphisms := by
      rw [hComp]
      infer_instance
    exact reflectsIsomorphisms_of_comp F H

/-- Every 2-cell is induced by pasting a 1-cell with the generic arrow.
The equality in the arrow category identifies both endpoints and the 2-cell. -/
theorem exists_genericArrowPasting_obj {s t : of X ⟶ of A} (α : s ⟶ t) :
    ∃ f : of X ⟶ of (K.cotensor Δ[1] A).obj, Arrow.mk (f ◁ κ) = Arrow.mk α :=
  (genericArrowPasting_isSmothering K X A).surjective (Arrow.mk α)

/-- A commutative square between the pastings of fixed 1-cells lifts to a
2-cell with the given right whiskerings. -/
theorem exists_genericArrowPasting_lift {f g : of X ⟶ of (K.cotensor Δ[1] A).obj}
    (τ₀ : f ≫ p₀ ⟶ g ≫ p₀) (τ₁ : f ≫ p₁ ⟶ g ≫ p₁)
    (w : (f ◁ κ) ≫ τ₁ = τ₀ ≫ (g ◁ κ)) :
    ∃ τ : f ⟶ g, τ ▷ p₀ = τ₀ ∧ τ ▷ p₁ = τ₁ := by
  let F := (K.cotensor Δ[1] A).genericArrowPasting X
  let sq : F.obj f ⟶ F.obj g := Arrow.homMk τ₀ τ₁ w.symm
  have := (genericArrowPasting_isSmothering K X A).full
  obtain ⟨τ, hτ⟩ := F.map_surjective sq
  exact ⟨τ, congrArg Arrow.Hom.left hτ, congrArg Arrow.Hom.right hτ⟩

/-- A 2-cell with invertible right whiskerings along both restrictions is invertible. -/
theorem isIso_of_genericArrowPasting_endpoints {f g : of X ⟶ of (K.cotensor Δ[1] A).obj}
    (τ : f ⟶ g) (h₀ : IsIso (τ ▷ p₀)) (h₁ : IsIso (τ ▷ p₁)) : IsIso τ := by
  let F := (K.cotensor Δ[1] A).genericArrowPasting X
  have : IsIso (F.map τ).left := h₀
  have : IsIso (F.map τ).right := h₁
  have : IsIso (F.map τ) := Arrow.isIso_of_isIso_left_of_isIso_right (F.map τ)
  have := (genericArrowPasting_isSmothering K X A).reflectsIsomorphisms
  exact isIso_of_reflects_iso τ F

end LeanFormalizations.InfinityCosmos
