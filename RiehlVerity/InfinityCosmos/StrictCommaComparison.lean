module

public import RiehlVerity.InfinityCosmos.CommaMap
public import RiehlVerity.InfinityCosmos.OplaxCommaMap
import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryExponentials

/-!
# Comparison of strict and oplax maps between comma ∞-categories

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Exercise 3.4.iii, p. 82](https://math.jhu.edu/~eriehl/elements.pdf#page=96), restricted
to strictly commuting cospan maps. The pullback-induced map of
[Proposition 3.4.5](https://math.jhu.edu/~eriehl/elements.pdf#page=91) realizes the
pasting of [Observation 3.4.8](https://math.jhu.edu/~eriehl/elements.pdf#page=94)
with transported identities, so the fixed-leg classification identifies it with
the chosen oplax comma map up to fibered isomorphism.

The proof uses Mathlib's
[whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L65-L85)
and [composition functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L462-L481)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno), and
[strictness and transport under whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L72)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno). The
[arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L61-L102),
[endpoint transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160),
and [functor on arrow categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L354)
are by Markus Himmel (copyright (c) 2020 Markus Himmel).
[Equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L69)
and [their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).

The simplicial calculation uses
[enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L66-L98)
and its [exchange law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L147-L157)
by Joël Riou (copyright (c) 2024 Joël Riou),
[edge extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L69-L85)
and [images of edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L113-L119)
by Joël Riou and Arnoud van der Leer (copyright (c) 2025 Joël Riou), and
[simplicial Yoneda naturality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L301-L310)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison).
The [functor on homotopy categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L597-L605)
is by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and
Emily Riehl). The [category of categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L69-L109)
is by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory
open SSet.HomotopyCategory (homMk)

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]

private theorem arrow_mk_homMk_eq_of_edge_eq {Q : SSet.{v}} {a b a' b' : Q _⦋0⦌}
    (e : Q.Edge a b) (e' : Q.Edge a' b') (h : e.edge = e'.edge) :
    Arrow.mk (homMk e) = Arrow.mk (homMk e') := by
  have hx := e.src_eq.symm.trans ((congrArg (Q.δ 1) h).trans e'.src_eq)
  have hy := e.tgt_eq.symm.trans ((congrArg (Q.δ 0) h).trans e'.tgt_eq)
  subst a' b'
  rw [Edge.ext h]

set_option backward.isDefEq.respectTransparency false in
private theorem genericArrow_postcompose (K : InfinityCosmos D) {X A A' : D}
    (x : X ⟶ (K.cotensor Δ[1] A).obj) (p : A ⟶ A') :
    Arrow.mk (ofHom (x ≫ (K.cotensor Δ[1] A).postcompose (K.cotensor Δ[1] A') p) ◁
      K.genericArrow A') = Arrow.mk ((ofHom x ◁ K.genericArrow A) ▷ ofHom p) := by
  let T := K.cotensor Δ[1] A
  let T' := K.cotensor Δ[1] A'
  let x' := x ≫ T.postcompose T' p
  let := K.functorSpaceQuasicategory X A
  change Arrow.mk (ofHom x' ◁ K.genericArrow A') = _
  -- The comparison of native hom-categories with homotopy categories is an isomorphism.
  let e := homFunctorIso X A'
  have hComp : homFunctor X A' ⋙ e.inv.toFunctor = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor e.hom_inv_id
  suffices h : (homFunctor X A').mapArrow.obj (Arrow.mk (ofHom x' ◁ K.genericArrow A')) =
      (homFunctor X A').mapArrow.obj (Arrow.mk ((ofHom x ◁ K.genericArrow A) ▷ ofHom p)) by
    have h' := congrArg e.inv.toFunctor.mapArrow.obj h
    change (homFunctor X A' ⋙ e.inv.toFunctor).mapArrow.obj _ =
      (homFunctor X A' ⋙ e.inv.toFunctor).mapArrow.obj _ at h'
    simpa only [hComp, Functor.mapArrow_obj, Functor.id_map, Arrow.mk_eq] using h'
  change Arrow.mk (twoCellEquiv (ofHom x' ◁ K.genericArrow A')) =
    (Bicategory.postcomp (of X) (ofHom p) ⋙ homFunctor X A').mapArrow.obj
      (Arrow.mk (ofHom x ◁ K.genericArrow A))
  rw [postcomp_comp_homFunctor]
  change Arrow.mk (twoCellEquiv (ofHom x' ◁ K.genericArrow A')) =
    Arrow.mk ((SSet.mapHomotopyCategory (eHomWhiskerLeft SSet.{v} X p)).map
      (twoCellEquiv (ofHom x ◁ K.genericArrow A)))
  rw [K.twoCellEquiv_whiskerLeft_genericArrow, K.twoCellEquiv_whiskerLeft_genericArrow,
    SSet.mapHomotopyCategory_map_homMk]
  apply arrow_mk_homMk_eq_of_edge_eq
  rw [Edge.map_edge, T.familyEdge_edge, T'.familyEdge_edge, ← SSet.yonedaEquiv_comp]
  congr 1
  -- The two edges come from the same family by evaluation of cotensor postcomposition.
  rw [SimplicialCotensor.homEquiv_apply, SimplicialCotensor.homEquiv_apply,
    eHomWhiskerRight_comp, SimplicialCotensor.eval_postcompose_assoc,
    eHom_whisker_exchange, Category.assoc]

variable {A B C A' B' C' : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (f' : B' ⟶ A') (g' : C' ⟶ A')
variable (r : C ⟶ C') (p : A ⟶ A') (q : B ⟶ B')
variable (hg : g ≫ p = r ≫ g') (hf : f ≫ p = q ≫ f')

local notation "b" => (ofHom (commaP0 K f g) ≫ ofHom q)
local notation "c" => (ofHom (commaP1 K f g) ≫ ofHom r)
local notation "m" => commaMap K f g f' g' r p q hg hf
local notation "β" => eqToHom (congrArg ofHom (Eq.symm hf))
local notation "γ" => eqToHom (congrArg ofHom hg)

/-- The strict pullback-induced map with its two specified projections. -/
@[expose] noncomputable def commaMapStrict : CommaMap K f' g' b c where
  hom := ofHom m
  fac₀ := congrArg ofHom (commaMap_p0 K f g f' g' r p q hg hf)
  fac₁ := congrArg ofHom (commaMap_p1 K f g f' g' r p q hg hf)

set_option backward.isDefEq.respectTransparency false in
/-- The strict pullback-induced map realizes the oplax pasting with transported identities. -/
theorem commaMapStrict_pastedCell :
    commaPastedCell K f' g' b c (commaMapStrict K f g f' g' r p q hg hf) =
      oplaxCommaCell K f g f' g' p q r β γ := by
  -- The strictness equalities only transport endpoints, so compare in the arrow category.
  apply (Arrow.mk_inj _ _).1
  calc
    _ = Arrow.mk (ofHom m ◁ commaCell K f' g') := by
      rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
      rfl
    _ = Arrow.mk (ofHom m ◁
        (ofHom (commaToInterval K f' g') ◁ K.genericArrow A')) :=
      congrArg (Bicategory.precomp (of A') (ofHom m)).mapArrow.obj
        (commaCell_eq_whiskerLeft_genericArrow K f' g')
    _ = Arrow.mk (ofHom (m ≫ commaToInterval K f' g') ◁ K.genericArrow A') := by
      simp only [Bicategory.comp_whiskerLeft, Bicategory.Strict.associator_eqToIso,
        eqToIso.hom, eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
    _ = Arrow.mk ((ofHom (commaToInterval K f g) ◁ K.genericArrow A) ▷ ofHom p) := by
      rw [commaMap_toInterval]
      exact genericArrow_postcompose K (commaToInterval K f g) p
    _ = Arrow.mk (commaCell K f g ▷ ofHom p) :=
      congrArg (Bicategory.postcomp (of (comma K f g)) (ofHom p)).mapArrow.obj
        (commaCell_eq_whiskerLeft_genericArrow K f g).symm
    _ = _ := by
      simp only [oplaxCommaCell, oplaxCospanPastedCell, Bicategory.Strict.associator_eqToIso,
        eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom, ← Category.assoc, eqToHom_trans,
        Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_eqToHom_comp]

/-- The strict pullback-induced map is isomorphic to the chosen oplax comma map
over both specified projections. -/
theorem commaMapStrict_fiberedIso :
    CommaFiberedIso K f' g' b c (commaMapStrict K f g f' g' r p q hg hf)
      (oplaxCommaMap K f g f' g' p q r β γ) :=
  (commaFiberedIso_oplaxCommaMap_iff K f g f' g' p q r β γ _).2
    (commaMapStrict_pastedCell K f g f' g' r p q hg hf)

end LeanFormalizations.InfinityCosmos
