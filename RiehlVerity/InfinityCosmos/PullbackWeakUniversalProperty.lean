module

public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryEquivalence
public import Mathlib.CategoryTheory.Comma.Arrow

import LeanFormalizations.Quasicategories.HomotopyPullbackFullness
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-!
# The weak universal property of pullbacks

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.3.1, pp. 73–74](https://math.jhu.edu/~eriehl/elements.pdf#page=87).
An ordinary pullback gives 1-cell induction. For a pullback along an
isofibration, conicality makes every simplicial representable send the square
to a pullback along a quasicategory isofibration. The fullness and conservativity
parts of Lemma 3.1.5 then give 2-cell induction and joint detection of invertibility
in the homotopy 2-category.

The proof uses Mathlib's
[pullback lifts, projections and extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L105-L127),
[flipping a pullback square](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L357-L358)
and [mapping a preserved pullback square](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L793-L802)
by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
The [enriched representable](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213)
is by Joël Riou (copyright (c) 2024 Joël Riou).
[Conical pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalPullbacks.lean#L25-L28)
and [preservation of conical limits by representables](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean#L51-L58)
are by Jon Eugster, Dagur Asgeirsson and Emily Riehl (copyright (c) 2025 Jon Eugster).
[Arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L74-L79),
[fixed-endpoint injectivity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L94-L102),
[equality of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L143)
and [their functoriality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L353)
are by Markus Himmel (copyright (c) 2020 Markus Himmel).
[Transport identities and composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L50-L62)
and [congruence on objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L277-L278)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
[Injectivity of faithful functors on morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L60-L63)
is by Kim Morrison (copyright (c) 2018 Kim Morrison).
[Preservation of isomorphisms by functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L502-L504)
is by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
[Reflection of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L42-L45)
is by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {P A E B : C} {q : P ⟶ A} {g : P ⟶ E} {f : A ⟶ B} {p : E ⟶ B}

/-- 1-cell induction for a pullback in the homotopy 2-category. -/
theorem pullback_oneCellInduction (sq : IsPullback q g f p) {X : C}
    (a : of X ⟶ of A) (e : of X ⟶ of E) (h : a ≫ ofHom f = e ≫ ofHom p) :
    ∃! x : of X ⟶ of P, x ≫ ofHom q = a ∧ x ≫ ofHom g = e := by
  refine ⟨ofHom (sq.lift a e h), ⟨sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩, ?_⟩
  rintro x ⟨hxq, hxg⟩
  exact sq.hom_ext (hxq.trans (sq.lift_fst _ _ _).symm) (hxg.trans (sq.lift_snd _ _ _).symm)

private theorem representable_isPullback (K : InfinityCosmos C) (sq : IsPullback q g f p)
    (hp : K.isofibrations p) (X : C) :
    IsPullback ((eCoyoneda SSet.{v} X).map q) ((eCoyoneda SSet.{v} X).map g)
      ((eCoyoneda SSet.{v} X).map f) ((eCoyoneda SSet.{v} X).map p) := by
  let : HasConicalPullback SSet.{v} p f := K.pullback p f hp
  exact ((eCoyoneda SSet.{v} X).map_isPullback sq.flip).flip

private theorem postcomp_arrow (X : C) {U V : C} [SSet.Quasicategory (sHom X U)]
    (r : U ⟶ V) {x y : of X ⟶ of U} (τ : x ⟶ y) :
    Arrow.mk ((homFunctor X V).map (τ ▷ ofHom r)) =
      Arrow.mk ((postcomposition X r).map τ) :=
  Functor.congr_obj (congrArg Functor.mapArrow (postcomp_comp_homFunctor X r)) (Arrow.mk τ)

/-- 2-cell induction for a pullback along an isofibration. Equality of arrow objects
encodes compatibility after identifying the endpoints by commutativity of the square. -/
theorem pullback_twoCellInduction (K : InfinityCosmos C) (sq : IsPullback q g f p)
    (hp : K.isofibrations p) {X : C} {x y : of X ⟶ of P}
    (α : x ≫ ofHom q ⟶ y ≫ ofHom q) (ε : x ≫ ofHom g ⟶ y ≫ ofHom g)
    (h : Arrow.mk (α ▷ ofHom f) = Arrow.mk (ε ▷ ofHom p)) :
    ∃ τ : x ⟶ y, τ ▷ ofHom q = α ∧ τ ▷ ofHom g = ε := by
  let : SSet.Quasicategory (sHom X P) := K.functorSpaceQuasicategory X P
  let : SSet.Quasicategory (sHom X A) := K.functorSpaceQuasicategory X A
  let : SSet.Quasicategory (sHom X E) := K.functorSpaceQuasicategory X E
  let : SSet.Quasicategory (sHom X B) := K.functorSpaceQuasicategory X B
  let F := eCoyoneda SSet.{v} X
  let q' : sHom X P ⟶ sHom X A := F.map q
  let g' : sHom X P ⟶ sHom X E := F.map g
  let f' : sHom X A ⟶ sHom X B := F.map f
  let p' : sHom X E ⟶ sHom X B := F.map p
  have sq' : IsPullback q' g' f' p' := representable_isPullback K sq hp X
  let : InnerFibration p' := ((quasicategoryIsofibrations_iff _).mp
    (K.representable_isofibration X hp)).1
  -- Reindex the given cells at the projected vertices of the simplicial pullback.
  let α' := eqToHom (postcomposition_obj X q x) ≫ (homFunctor X A).map α ≫
    eqToHom (postcomposition_obj X q y).symm
  let ε' := eqToHom (postcomposition_obj X g x) ≫ (homFunctor X E).map ε ≫
    eqToHom (postcomposition_obj X g y).symm
  have hα : Arrow.mk α' = Arrow.mk ((homFunctor X A).map α) :=
    (Arrow.mk_eq_mk_iff _ _).mpr ⟨postcomposition_obj X q x, postcomposition_obj X q y, rfl⟩
  have hε : Arrow.mk ε' = Arrow.mk ((homFunctor X E).map ε) :=
    (Arrow.mk_eq_mk_iff _ _).mpr ⟨postcomposition_obj X g x, postcomposition_obj X g y, rfl⟩
  have hh : Arrow.mk ((mapHomotopyCategory f').map α') =
      Arrow.mk ((mapHomotopyCategory p').map ε') :=
    (congrArg (mapHomotopyCategory f').mapArrow.obj hα).trans <|
      (postcomp_arrow X f α).symm.trans <|
        (congrArg (homFunctor X B).mapArrow.obj h).trans <|
          (postcomp_arrow X p ε).trans <|
            (congrArg (mapHomotopyCategory p').mapArrow.obj hε).symm
  -- The endpoint equalities recovered from the arrow objects agree with those of the square.
  obtain ⟨_, hy, hh⟩ := (Arrow.mk_eq_mk_iff _ _).mp hh
  obtain ⟨t, htq, htg⟩ := exists_hom_of_isPullback_of_innerFibration sq'
    (x := homEquiv' X P x) (y := homEquiv' X P y) α' ε' (by
      have hh' := congrArg (fun t ↦ t ≫ eqToHom hy) hh
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hh'
      exact hh')
  let τ : x ⟶ y := twoCellEquiv.symm t
  have ht : (homFunctor X P).map τ = t := twoCellEquiv.apply_symm_apply t
  refine ⟨τ, ?_, ?_⟩
  · apply (homFunctor X A).map_injective
    apply (Arrow.mk_inj _ _).mp
    refine (postcomp_arrow X q τ).trans ?_
    change Arrow.mk ((mapHomotopyCategory q').map ((homFunctor X P).map τ)) = _
    rw [ht]
    exact (congrArg Arrow.mk htq).trans hα
  · apply (homFunctor X E).map_injective
    apply (Arrow.mk_inj _ _).mp
    refine (postcomp_arrow X g τ).trans ?_
    change Arrow.mk ((mapHomotopyCategory g').map ((homFunctor X P).map τ)) = _
    rw [ht]
    exact (congrArg Arrow.mk htg).trans hε

/-- The two projections of a pullback along an isofibration jointly detect
invertible 2-cells in the homotopy 2-category. -/
theorem pullback_twoCellConservativity (K : InfinityCosmos C) (sq : IsPullback q g f p)
    (hp : K.isofibrations p) {X : C} {x y : of X ⟶ of P} (τ : x ⟶ y)
    [IsIso (τ ▷ ofHom q)] [IsIso (τ ▷ ofHom g)] : IsIso τ := by
  let : SSet.Quasicategory (sHom X P) := K.functorSpaceQuasicategory X P
  let : SSet.Quasicategory (sHom X A) := K.functorSpaceQuasicategory X A
  let : SSet.Quasicategory (sHom X B) := K.functorSpaceQuasicategory X B
  have hq : IsIso ((postcomposition X q).map τ) := by
    rw [← postcomp_comp_homFunctor]
    exact (homFunctor X A).map_isIso (τ ▷ ofHom q)
  have hg : IsIso ((postcomposition X g).map τ) := by
    rw [← postcomp_comp_homFunctor]
    exact (homFunctor X E).map_isIso (τ ▷ ofHom g)
  have : IsIso ((homFunctor X P).map τ) :=
    (isIso_iff_of_isPullback_of_quasicategoryIsofibrations (A := sHom X A) (B := sHom X B)
      (representable_isPullback K sq hp X) (K.representable_isofibration X hp) _).mpr ⟨hq, hg⟩
  exact isIso_of_reflects_iso τ (homFunctor X P)

end LeanFormalizations.InfinityCosmos
