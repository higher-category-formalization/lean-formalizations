module
public import RiehlVerity.InfinityCosmos.CommaConstruction

import RiehlVerity.InfinityCosmos.ArrowPastingFactorization
import LeanFormalizations.InfinityCosmos.ArrowWeakUniversalProperty
import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryProducts
import RiehlVerity.InfinityCosmos.PullbackWeakUniversalProperty
import all RiehlVerity.InfinityCosmos.CommaConstruction

/-!
# The weak universal property of the comma ∞-category

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.4.6, pp. 78–79](https://math.jhu.edu/~eriehl/elements.pdf#page=92).
The canonical comma 2-cell gives 1-cell induction, 2-cell induction, and
2-cell conservativity in the homotopy 2-category. The proofs combine the
arrow and pullback weak universal properties with the native product projections.

The proof uses Mathlib's
[arrow objects and square projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L102),
[arrow equality and transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L128-L143),
[square constructor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L162-L169),
and [functor on arrow categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L353)
by Markus Himmel (copyright (c) 2020 Markus Himmel).
The [whiskering and associator laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61-L116)
and [postcomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L480)
are by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno). The
[strict associator formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L55)
is by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno).
The [transport identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L36-L62)
and [congruence on functor objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L277-L278)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
The [product fan universal property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L60-L101)
is by Kim Morrison and Bhavik Mehta (copyright (c) 2018 Kim Morrison).
The [binary product projections, lifts and maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L55-L163)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
[Products of functors with common domain](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Products/Basic.lean#L268-L275)
and [invertibility in product categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Products/Basic.lean#L111-L120)
are by Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison).
The [bijection criterion for full faithfulness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L236-L242)
is by Kim Morrison (copyright (c) 2018 Kim Morrison). The
[preservation of isomorphisms by functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L502-L504)
is by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
[Reflection of isomorphisms by fully faithful functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L42-L53)
is by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A)
variable {X : D} {a a' : of X ⟶ of (comma K f g)}

local notation "p₀" => ofHom (commaP0 K f g)
local notation "p₁" => ofHom (commaP1 K f g)
local notation "φ" => commaCell K f g
local notation "q" => ofHom (commaProjection K f g)
local notation "i" => ofHom (commaToInterval K f g)
local notation "T" => K.cotensor Δ[1] A
local notation "endpoint₀" => SimplicialCotensor.intervalEndpoint T 0
local notation "endpoint₁" => SimplicialCotensor.intervalEndpoint T 1
local notation "e₀" => ofHom endpoint₀
local notation "e₁" => ofHom endpoint₁

private theorem comma_pasting_factorization (X : D) :
    arrowPasting (of X) φ =
      Bicategory.postcomp (of X) i ⋙ SimplicialCotensor.genericArrowPasting T X :=
  genericArrowPasting_factorization K X A i (commaCell_eq_whiskerLeft_genericArrow K f g)

/-- Every 2-cell over the cospan is induced by a 1-cell into the comma object.
The equality in the arrow category records the pasted 2-cell with its endpoint identifications. -/
theorem comma_oneCellInduction (b : of X ⟶ of B) (c : of X ⟶ of C)
    (α : b ≫ ofHom f ⟶ c ≫ ofHom g) :
    ∃ a : of X ⟶ of (comma K f g),
      a ≫ p₀ = b ∧ a ≫ p₁ = c ∧ Arrow.mk (a ◁ φ) = Arrow.mk α := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨h, hh⟩ := exists_genericArrowPasting_obj K X A α
  have h₀ : h ≫ e₀ = b ≫ ofHom f := congrArg Arrow.left hh
  have h₁ : h ≫ e₁ = c ≫ ofHom g := congrArg Arrow.right hh
  let b' : X ⟶ B := b
  let c' : X ⟶ C := c
  let baseLift : X ⟶ C ⨯ B := prod.lift c' b'
  let h' : X ⟶ SimplicialCotensor.obj T := h
  have w : baseLift ≫ prod.map g f = h' ≫ prod.lift endpoint₁ endpoint₀ := by
    apply prod.hom_ext
    · dsimp only [baseLift]
      rw [Category.assoc, prod.map_fst, ← Category.assoc, Category.assoc h',
        prod.lift_fst, prod.lift_fst]
      exact h₁.symm
    · dsimp only [baseLift]
      rw [Category.assoc, prod.map_snd, ← Category.assoc, Category.assoc h',
        prod.lift_snd, prod.lift_snd]
      exact h₀.symm
  obtain ⟨a, ⟨haq, hai⟩, _⟩ := pullback_oneCellInduction (comma_isPullback K f g)
    (ofHom baseLift) h w
  refine ⟨a, ?_, ?_, ?_⟩
  · change (show X ⟶ comma K f g from a) ≫ (commaProjection K f g ≫ prod.snd) = b'
    rw [← Category.assoc]
    exact (congrArg (fun m : X ⟶ C ⨯ B ↦ m ≫ prod.snd) haq).trans (prod.lift_snd c' b')
  · change (show X ⟶ comma K f g from a) ≫ (commaProjection K f g ≫ prod.fst) = c'
    rw [← Category.assoc]
    exact (congrArg (fun m : X ⟶ C ⨯ B ↦ m ≫ prod.fst) haq).trans (prod.lift_fst c' b')
  · refine (Functor.congr_obj (comma_pasting_factorization K f g X) a).trans ?_
    change (SimplicialCotensor.genericArrowPasting T X).obj (a ≫ i) = Arrow.mk α
    rw [hai]
    exact hh

private theorem arrow_whiskerRight_comp {U V W : D} {s t : of X ⟶ of U}
    (τ : s ⟶ t) (r : U ⟶ V) (k : V ⟶ W) :
    Arrow.mk (τ ▷ ofHom (r ≫ k)) = Arrow.mk (τ ▷ ofHom r ▷ ofHom k) := by
  refine (Arrow.mk_eq_mk_iff _ _).mpr
    ⟨(Bicategory.Strict.assoc s (ofHom r) (ofHom k)).symm,
      (Bicategory.Strict.assoc t (ofHom r) (ofHom k)).symm, ?_⟩
  exact (Bicategory.whiskerRight_comp τ (ofHom r) (ofHom k)).trans (by
    rw [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso]
    rfl)

include K in
private theorem product_twoCell_components [HasBinaryProducts D] (U V : D)
    (s t : of X ⟶ of (U ⨯ V)) :
    Function.Bijective
      (fun τ : s ⟶ t ↦
        (τ ▷ ofHom (prod.fst : U ⨯ V ⟶ U), τ ▷ ofHom (prod.snd : U ⨯ V ⟶ V))) := by
  let F : ULift.{v} WalkingPair → D := fun j ↦ match j.down with
    | .left => U
    | .right => V
  let fan : Fan F := Fan.mk (U ⨯ V) (fun j ↦ match j with
    | ⟨.left⟩ => prod.fst
    | ⟨.right⟩ => prod.snd)
  have H : IsLimit fan := Fan.IsLimit.mk fan
    (fun c ↦ prod.lift (c.proj ⟨.left⟩) (c.proj ⟨.right⟩))
    (fun c j ↦ by
      rcases j with ⟨_ | _⟩
      · exact prod.lift_fst _ _
      · exact prod.lift_snd _ _)
    (fun c m w ↦ prod.hom_ext ((w ⟨.left⟩).trans (prod.lift_fst _ _).symm)
      ((w ⟨.right⟩).trans (prod.lift_snd _ _).symm))
  have h := productProjectionFunctor_map_bijective K fan X H s t
  constructor
  · intro α β hαβ
    apply h.injective
    funext j
    rcases j with ⟨_ | _⟩
    · exact congrArg Prod.fst hαβ
    · exact congrArg Prod.snd hαβ
  · rintro ⟨α, β⟩
    let γ : (productProjectionFunctor fan X).obj s ⟶ (productProjectionFunctor fan X).obj t :=
      fun j ↦ match j with | ⟨.left⟩ => α | ⟨.right⟩ => β
    obtain ⟨τ, hτ⟩ := h.surjective γ
    exact ⟨τ, Prod.ext (congrFun hτ ⟨.left⟩) (congrFun hτ ⟨.right⟩)⟩

include K in
private theorem product_arrow_ext [HasBinaryProducts D] {U V : D}
    {s t s' t' : of X ⟶ of (U ⨯ V)}
    (τ : s ⟶ t) (τ' : s' ⟶ t')
    (hf : Arrow.mk (τ ▷ ofHom (prod.fst : U ⨯ V ⟶ U)) = Arrow.mk (τ' ▷ ofHom prod.fst))
    (hs : Arrow.mk (τ ▷ ofHom (prod.snd : U ⨯ V ⟶ V)) = Arrow.mk (τ' ▷ ofHom prod.snd)) :
    Arrow.mk τ = Arrow.mk τ' := by
  have h₀ : s = s' := prod.hom_ext (X := U) (Y := V) (congrArg Arrow.left hf) (congrArg Arrow.left hs)
  have h₁ : t = t' := prod.hom_ext (X := U) (Y := V) (congrArg Arrow.right hf) (congrArg Arrow.right hs)
  subst s' t'
  apply congrArg Arrow.mk
  exact (product_twoCell_components K U V s t).injective
    (Prod.ext ((Arrow.mk_inj _ _).mp hf) ((Arrow.mk_inj _ _).mp hs))

private theorem arrow_mk_transport {H : Type*} [Category H] {s t s' t' : H}
    (τ : s ⟶ t) (hs : s' = s) (ht : t' = t) :
    Arrow.mk (eqToHom hs ≫ τ ≫ eqToHom ht.symm) = Arrow.mk τ :=
  (Arrow.mk_eq_mk_iff _ _).mpr ⟨hs, ht, rfl⟩

/-- Compatible 2-cells on the two legs of the comma cone lift to a 2-cell
between the given 1-cells into the comma object. -/
theorem comma_twoCellInduction
    (τ₀ : a ≫ p₀ ⟶ a' ≫ p₀) (τ₁ : a ≫ p₁ ⟶ a' ≫ p₁)
    (w : (a ◁ φ) ≫
        ((α_ a p₁ (ofHom g)).inv ≫ (τ₁ ▷ ofHom g) ≫ (α_ a' p₁ (ofHom g)).hom) =
      ((α_ a p₀ (ofHom f)).inv ≫ (τ₀ ▷ ofHom f) ≫ (α_ a' p₀ (ofHom f)).hom) ≫
        (a' ◁ φ)) :
    ∃ τ : a ⟶ a', τ ▷ p₀ = τ₀ ∧ τ ▷ p₁ = τ₁ := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let F := arrowPasting (of X) φ
  let G := Bicategory.postcomp (of X) i ⋙ SimplicialCotensor.genericArrowPasting T X
  have hFG : F = G := comma_pasting_factorization K f g X
  -- Move the given square to the arrow comparison for the two interval maps.
  let sq : F.obj a ⟶ F.obj a' := Arrow.homMk _ _ w.symm
  let sq' : G.obj a ⟶ G.obj a' :=
    eqToHom (Functor.congr_obj hFG a).symm ≫ sq ≫ eqToHom (Functor.congr_obj hFG a')
  obtain ⟨ε, hε₀, hε₁⟩ :=
    exists_genericArrowPasting_lift K X A sq'.left sq'.right sq'.w.symm
  -- Assemble the leg cells in the order of the chosen base product, (p₁, p₀).
  obtain ⟨β, hβ⟩ := (product_twoCell_components K C B (a ≫ q) (a' ≫ q)).surjective
    ((α_ a q (ofHom (prod.fst : C ⨯ B ⟶ C))).hom ≫ τ₁ ≫ (α_ a' q (ofHom prod.fst)).inv,
      (α_ a q (ofHom (prod.snd : C ⨯ B ⟶ B))).hom ≫ τ₀ ≫ (α_ a' q (ofHom prod.snd)).inv)
  let base : C ⨯ B ⟶ A ⨯ A := prod.map g f
  let endpoint : SimplicialCotensor.obj T ⟶ A ⨯ A := prod.lift endpoint₁ endpoint₀
  have hβ₀ := congrArg Prod.snd hβ
  have hβ₁ := congrArg Prod.fst hβ
  dsimp only at hβ₀ hβ₁
  have hβ₀' : Arrow.mk (β ▷ ofHom (prod.snd : C ⨯ B ⟶ B)) = Arrow.mk τ₀ := by
    erw [hβ₀]
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    exact arrow_mk_transport τ₀ (Bicategory.Strict.assoc a q (ofHom prod.snd))
      (Bicategory.Strict.assoc a' q (ofHom prod.snd))
  have hβ₁' : Arrow.mk (β ▷ ofHom (prod.fst : C ⨯ B ⟶ C)) = Arrow.mk τ₁ := by
    erw [hβ₁]
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    exact arrow_mk_transport τ₁ (Bicategory.Strict.assoc a q (ofHom prod.fst))
      (Bicategory.Strict.assoc a' q (ofHom prod.fst))
  have hε₀' : Arrow.mk (ε ▷ e₀) = Arrow.mk (τ₀ ▷ ofHom f) := by
    rw [hε₀]
    simp only [sq', Arrow.comp_left, Arrow.eqToHom_left]
    refine (arrow_mk_transport sq.left (congrArg Arrow.left (Functor.congr_obj hFG a).symm)
      (congrArg Arrow.left (Functor.congr_obj hFG a').symm)).trans ?_
    change Arrow.mk ((α_ a p₀ (ofHom f)).inv ≫ (τ₀ ▷ ofHom f) ≫ (α_ a' p₀ (ofHom f)).hom) = _
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    exact arrow_mk_transport (τ₀ ▷ ofHom f)
      (Bicategory.Strict.assoc a p₀ (ofHom f)).symm
      (Bicategory.Strict.assoc a' p₀ (ofHom f)).symm
  have hε₁' : Arrow.mk (ε ▷ e₁) = Arrow.mk (τ₁ ▷ ofHom g) := by
    rw [hε₁]
    simp only [sq', Arrow.comp_right, Arrow.eqToHom_right]
    refine (arrow_mk_transport sq.right (congrArg Arrow.right (Functor.congr_obj hFG a).symm)
      (congrArg Arrow.right (Functor.congr_obj hFG a').symm)).trans ?_
    change Arrow.mk ((α_ a p₁ (ofHom g)).inv ≫ (τ₁ ▷ ofHom g) ≫ (α_ a' p₁ (ofHom g)).hom) = _
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
    exact arrow_mk_transport (τ₁ ▷ ofHom g)
      (Bicategory.Strict.assoc a p₁ (ofHom g)).symm
      (Bicategory.Strict.assoc a' p₁ (ofHom g)).symm
  -- The two cells agree over the endpoint pair because both projections agree.
  have hcompat : Arrow.mk (β ▷ ofHom base) = Arrow.mk (ε ▷ ofHom endpoint) := by
    apply product_arrow_ext K
    · calc
        Arrow.mk ((β ▷ ofHom base) ▷ ofHom (prod.fst : A ⨯ A ⟶ A)) =
            Arrow.mk ((β ▷ ofHom (prod.fst : C ⨯ B ⟶ C)) ▷ ofHom g) := by
          rw [← arrow_whiskerRight_comp, ← arrow_whiskerRight_comp]
          change Arrow.mk (β ▷ ofHom (prod.map g f ≫ prod.fst)) =
            Arrow.mk (β ▷ ofHom (prod.fst ≫ g))
          erw [prod.map_fst]
        _ = Arrow.mk (τ₁ ▷ ofHom g) :=
          congrArg (Bicategory.postcomp (of X) (ofHom g)).mapArrow.obj hβ₁'
        _ = Arrow.mk (ε ▷ e₁) := hε₁'.symm
        _ = Arrow.mk ((ε ▷ ofHom endpoint) ▷ ofHom (prod.fst : A ⨯ A ⟶ A)) := by
          rw [← arrow_whiskerRight_comp]
          change _ = Arrow.mk (ε ▷ ofHom (prod.lift _ _ ≫ prod.fst))
          erw [prod.lift_fst]
    · calc
        Arrow.mk ((β ▷ ofHom base) ▷ ofHom (prod.snd : A ⨯ A ⟶ A)) =
            Arrow.mk ((β ▷ ofHom (prod.snd : C ⨯ B ⟶ B)) ▷ ofHom f) := by
          rw [← arrow_whiskerRight_comp, ← arrow_whiskerRight_comp]
          change Arrow.mk (β ▷ ofHom (prod.map g f ≫ prod.snd)) =
            Arrow.mk (β ▷ ofHom (prod.snd ≫ f))
          erw [prod.map_snd]
        _ = Arrow.mk (τ₀ ▷ ofHom f) :=
          congrArg (Bicategory.postcomp (of X) (ofHom f)).mapArrow.obj hβ₀'
        _ = Arrow.mk (ε ▷ e₀) := hε₀'.symm
        _ = Arrow.mk ((ε ▷ ofHom endpoint) ▷ ofHom (prod.snd : A ⨯ A ⟶ A)) := by
          rw [← arrow_whiskerRight_comp]
          change _ = Arrow.mk (ε ▷ ofHom (prod.lift _ _ ≫ prod.snd))
          erw [prod.lift_snd]
  obtain ⟨τ, hτq, _⟩ := pullback_twoCellInduction K (comma_isPullback K f g)
    (K.isofibration_intervalEndpointPair_of_cosmos A) β ε hcompat
  refine ⟨τ, ?_, ?_⟩
  · apply (Arrow.mk_inj _ _).mp
    refine (arrow_whiskerRight_comp τ (commaProjection K f g) (prod.snd : C ⨯ B ⟶ B)).trans ?_
    erw [hτq]
    exact hβ₀'

  · apply (Arrow.mk_inj _ _).mp
    refine (arrow_whiskerRight_comp τ (commaProjection K f g) (prod.fst : C ⨯ B ⟶ C)).trans ?_
    erw [hτq]
    exact hβ₁'

private theorem isIso_of_arrow_mk_eq {H : Type*} [Category H] {s t s' t' : H}
    {τ : s ⟶ t} {τ' : s' ⟶ t'} (h : Arrow.mk τ = Arrow.mk τ') (h' : IsIso τ') : IsIso τ := by
  obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  rw [e]
  infer_instance

include K in
private theorem product_twoCell_isIso [HasBinaryProducts D] {U V : D} {s t : of X ⟶ of (U ⨯ V)}
    (β : s ⟶ t)
    (h₁ : IsIso (β ▷ ofHom (prod.fst : U ⨯ V ⟶ U)))
    (h₀ : IsIso (β ▷ ofHom (prod.snd : U ⨯ V ⟶ V))) : IsIso β := by
  let F := (Bicategory.postcomp (of X) (ofHom (prod.fst : U ⨯ V ⟶ U))).prod'
    (Bicategory.postcomp (of X) (ofHom (prod.snd : U ⨯ V ⟶ V)))
  have hF : Nonempty F.FullyFaithful :=
    (Functor.FullyFaithful.nonempty_iff_map_bijective F).mpr (product_twoCell_components K U V)
  obtain ⟨hF⟩ := hF
  have := hF.reflectsIsomorphisms
  have : IsIso (F.map β) := (isIso_prod_iff _ _).mpr ⟨h₁, h₀⟩
  exact isIso_of_reflects_iso β F

/-- The two comma projections jointly detect invertible 2-cells. -/
theorem comma_twoCellConservativity (τ : a ⟶ a')
    (h₀ : IsIso (τ ▷ p₀)) (h₁ : IsIso (τ ▷ p₁)) : IsIso τ := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  have : IsIso (τ ▷ q) := product_twoCell_isIso K (τ ▷ q)
    (isIso_of_arrow_mk_eq (arrow_whiskerRight_comp τ (commaProjection K f g) prod.fst).symm h₁)
    (isIso_of_arrow_mk_eq (arrow_whiskerRight_comp τ (commaProjection K f g) prod.snd).symm h₀)
  have hε₀ : IsIso (τ ▷ i ▷ e₀) := by
    apply isIso_of_arrow_mk_eq ((arrow_whiskerRight_comp τ _ _).symm.trans ?_)
      ((Bicategory.postcomp (of X) (ofHom f)).map_isIso (τ ▷ p₀))
    erw [commaToInterval_endpoint_zero]
    exact arrow_whiskerRight_comp τ (commaP0 K f g) f
  have hε₁ : IsIso (τ ▷ i ▷ e₁) := by
    apply isIso_of_arrow_mk_eq ((arrow_whiskerRight_comp τ _ _).symm.trans ?_)
      ((Bicategory.postcomp (of X) (ofHom g)).map_isIso (τ ▷ p₁))
    erw [commaToInterval_endpoint_one]
    exact arrow_whiskerRight_comp τ (commaP1 K f g) g
  have : IsIso (τ ▷ i) := isIso_of_genericArrowPasting_endpoints K X A _ hε₀ hε₁
  exact pullback_twoCellConservativity K (comma_isPullback K f g)
    (K.isofibration_intervalEndpointPair_of_cosmos A) τ

end

end LeanFormalizations.InfinityCosmos
