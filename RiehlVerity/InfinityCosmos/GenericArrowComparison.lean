module

public import RiehlVerity.InfinityCosmos.GenericArrow

/-!
# The comparison for the generic arrow

Riehl–Verity, [*Elements of ∞-Category Theory*, (3.2.4) and the proof of
Proposition 3.2.5](https://math.jhu.edu/~eriehl/elements.pdf#page=83).
Pasting with the generic arrow of the interval cotensor gives a functor
from the native hom-category into the arrow category of a native hom-category.
The cotensor isomorphism identifies this functor with the standard comparison
from the homotopy category of the simplicial arrow object. Each side of a
square is induced by the corresponding cotensor restriction in every degree.

The proof uses Mathlib's
[bicategorical whiskering and exchange law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L54-L116)
and [postcomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L481)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).
The [arrow objects and square projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L61-L79),
[endpoint transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L130-L134),
[square constructor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L163-L170),
and [functor on arrow categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L355)
are by Markus Himmel (copyright (c) 2020 Markus Himmel). The
[functor equality and transport lemmas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L248-L283)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).

The simplicial endpoint computation uses
[enriched ordinary composition and whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L55-L98)
by Joël Riou (copyright (c) 2024 Joël Riou),
[monoidal interchange](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Category.lean#L322-L330)
and [unitor naturality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Category.lean#L555-L563)
by Michael Jendrusch, Kim Morrison, Bhavik Mehta and Jakob von Raumer
(copyright (c) 2018 Michael Jendrusch), and the
[cartesian monoidal projection formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L238-L288)
and [unit and symmetry projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L368-L426)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz).
The [constant simplicial maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Basic.lean#L50-L58)
are by Johan Commelin, Kim Morrison and Adam Topaz (copyright (c) 2021 Kim Morrison).
The [interval vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L237-L247)
are by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou
(copyright (c) 2021 Kim Morrison).

The object comparison uses the
[simplicial unit-hom equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou), the
[ordinary map-to-vertex equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L63-L66)
by Joël Riou (copyright (c) 2024 Joël Riou),
[uncurrying from the tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L452-L462)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright (c) 2020 Kim Morrison),
and [edge extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L69-L85)
by Joël Riou and Arnoud van der Leer (copyright (c) 2025 Joël Riou).
The [edge classes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L568-L570)
and the [homotopy-category functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L597-L613)
are by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro
and Emily Riehl). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched MonoidalClosed SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.SimplicialCotensor

open HomotopyTwoCategory
open Quasicategories Quasicategories.ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A : C}
variable (T : SimplicialCotensor (Δ[1] : SSet.{v}) A) (X : C)

/-- The native arrow comparison pastes 1-cells with the generic arrow and
right-whiskers 2-cells with each of the two restrictions. -/
def genericArrowPasting : (of X ⟶ of T.obj) ⥤ Arrow (of X ⟶ of A) where
  obj f := Arrow.mk (f ◁ T.genericArrow)
  map τ := Arrow.homMk (τ ▷ ofHom (T.intervalEndpoint 0)) (τ ▷ ofHom (T.intervalEndpoint 1))
    (Bicategory.whisker_exchange τ T.genericArrow).symm
  map_id _ := Arrow.hom_ext _ _ (Bicategory.id_whiskerRight _ _) (Bicategory.id_whiskerRight _ _)
  map_comp τ σ := Arrow.hom_ext _ _
    (Bicategory.comp_whiskerRight τ σ _) (Bicategory.comp_whiskerRight τ σ _)

/-- The image of a 1-cell is its left whiskering of the generic arrow. -/
theorem genericArrowPasting_obj (f : of X ⟶ of T.obj) :
    (T.genericArrowPasting X).obj f = Arrow.mk (f ◁ T.genericArrow) := rfl

/-- The source side of the native square is right whiskering with restriction at zero. -/
theorem genericArrowPasting_map_left {f g : of X ⟶ of T.obj} (τ : f ⟶ g) :
    ((T.genericArrowPasting X).map τ).left = τ ▷ ofHom (T.intervalEndpoint 0) := rfl

/-- The target side of the native square is right whiskering with restriction at one. -/
theorem genericArrowPasting_map_right {f g : of X ⟶ of T.obj} (τ : f ⟶ g) :
    ((T.genericArrowPasting X).map τ).right = τ ▷ ofHom (T.intervalEndpoint 1) := rfl

section

open MonoidalCategory

/-- Evaluation at either interval vertex agrees as a simplicial map with
postcomposition by the corresponding cotensor restriction. -/
theorem homIso_hom_comp_arrowEndpoint (i : Fin 2) :
    (T.homIso X).hom ≫ arrowEndpoint (sHom X A) i =
      (eCoyoneda SSet.{v} X).map (T.intervalEndpoint i) := by
  have hRestriction := T.eval_restrict (unit A) (SSet.const (stdSimplex.obj₀Equiv.symm i))
  change eId SSet.{v} A ≫ eHomWhiskerRight SSet.{v} (T.intervalEndpoint i) A =
    SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ T.eval at hRestriction
  rw [← eHomEquiv_id, eHomWhiskerRight, ← Category.assoc, leftUnitor_inv_naturality,
    Category.assoc, ← tensorHom_def'_assoc, ← eHomEquiv_comp, Category.comp_id] at hRestriction
  -- In the product, placing the vertex before the swap puts it in the second factor.
  let H := sHom X T.obj
  have h : leftCylinderEndpoint i H ≫ (β_ (Δ[1] : SSet.{v}) H).hom =
      (ρ_ H).inv ≫ H ◁ SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  change curry ((β_ (Δ[1] : SSet.{v}) H).hom ≫ H ◁ T.eval ≫ sHomComp X T.obj A) ≫
    arrowEndpoint (sHom X A) i = eHomWhiskerLeft SSet.{v} X (T.intervalEndpoint i)
  rw [curry_arrowEndpoint, ← Category.assoc, h, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← hRestriction]
  rfl

end

private theorem evaluatedEdge_edge_eq_familyEdge_edge (f : X ⟶ T.obj) :
    (evaluatedEdge ((T.homIso X).hom.app _ (homEquiv' X T.obj f))).edge =
      (T.familyEdge f).edge := by
  rw [evaluatedEdge_edge_uncurry, T.familyEdge_edge]
  have hVertex : (SSet.unitHomEquiv _).symm ((T.homIso X).hom.app _ (homEquiv' X T.obj f)) =
      eHomEquiv SSet f ≫ (T.homIso X).hom := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hVertex]
  change _ = SSet.yonedaEquiv (uncurry' ((𝟙 _) ≫ eHomEquiv SSet f ≫ (T.homIso X).hom))
  rw [Category.id_comp]

private theorem arrow_mk_homMk_eq_of_edge_eq {B : SSet.{v}} {a b a' b' : B _⦋0⦌}
    (e : B.Edge a b) (g : B.Edge a' b') (h : e.edge = g.edge) : Arrow.mk (homMk e) = Arrow.mk (homMk g) := by
  have hx := e.src_eq.symm.trans ((congrArg (B.δ 1) h).trans g.src_eq)
  have hy := e.tgt_eq.symm.trans ((congrArg (B.δ 0) h).trans g.tgt_eq)
  subst a' b'
  rw [Edge.ext h]

private theorem standardComparison_obj [SSet.Quasicategory (sHom T.obj A)] (f : X ⟶ T.obj) :
    (comparison (sHom X A)).obj ((mapHomotopyCategory (T.homIso X).hom).obj
      ((homFunctor X T.obj).obj (ofHom f))) =
        Arrow.mk (twoCellEquiv (ofHom f ◁ T.genericArrow)) := by
  rw [T.twoCellEquiv_whiskerLeft_genericArrow]
  exact arrow_mk_homMk_eq_of_edge_eq _ _ (evaluatedEdge_edge_eq_familyEdge_edge T X f)

private theorem postcomp_comp_homFunctor_eq_endpoint
    [SSet.Quasicategory (sHom X T.obj)] (i : Fin 2) :
    Bicategory.postcomp (of X) (ofHom (T.intervalEndpoint i)) ⋙ homFunctor X A =
      homFunctor X T.obj ⋙ mapHomotopyCategory (T.homIso X).hom ⋙
        mapHomotopyCategory (arrowEndpoint (sHom X A) i) := by
  rw [postcomp_comp_homFunctor]
  have h := congrArg Cat.Hom.toFunctor
    (SSet.hoFunctor.map_comp (T.homIso X).hom (arrowEndpoint (sHom X A) i))
  change mapHomotopyCategory ((T.homIso X).hom ≫ arrowEndpoint (sHom X A) i) =
    mapHomotopyCategory (T.homIso X).hom ⋙ mapHomotopyCategory (arrowEndpoint (sHom X A) i) at h
  rw [T.homIso_hom_comp_arrowEndpoint X i] at h
  exact congrArg (homFunctor X T.obj ⋙ ·) h

/-- Native pasting with the interval cotensor's generic arrow is the standard
comparison under the native hom-category functors and the cotensor isomorphism. -/
theorem genericArrowPasting_comp_mapArrow [SSet.Quasicategory (sHom T.obj A)]
    [SSet.Quasicategory (sHom X T.obj)] :
    T.genericArrowPasting X ⋙ (homFunctor X A).mapArrow =
      homFunctor X T.obj ⋙ mapHomotopyCategory (T.homIso X).hom ⋙ comparison (sHom X A) := by
  let F := T.genericArrowPasting X ⋙ (homFunctor X A).mapArrow
  let G := homFunctor X T.obj ⋙ mapHomotopyCategory (T.homIso X).hom ⋙ comparison (sHom X A)
  have hObj (f : of X ⟶ of T.obj) : F.obj f = G.obj f :=
    (standardComparison_obj T X f).symm
  change F = G
  refine CategoryTheory.Functor.ext hObj ?_
  intro f g τ
  apply Arrow.hom_ext
  -- Project the transported square to its two sides.
  · simp only [Arrow.comp_left, Arrow.eqToHom_left]
    exact Functor.congr_hom (postcomp_comp_homFunctor_eq_endpoint T X 0) τ
  · simp only [Arrow.comp_right, Arrow.eqToHom_right]
    exact Functor.congr_hom (postcomp_comp_homFunctor_eq_endpoint T X 1) τ

end

end LeanFormalizations.InfinityCosmos.SimplicialCotensor

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories.ArrowHomotopyComparison

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- In any ∞-cosmos, the pasting functor of the chosen interval cotensor
agrees with the standard arrow homotopy-category comparison. -/
theorem genericArrowPasting_comp_mapArrow (K : InfinityCosmos C) (X A : C) :
    (K.cotensor Δ[1] A).genericArrowPasting X ⋙ (homFunctor X A).mapArrow =
      homFunctor X (K.cotensor Δ[1] A).obj ⋙
        mapHomotopyCategory ((K.cotensor Δ[1] A).homIso X).hom ⋙ comparison (sHom X A) := by
  let := K.functorSpaceQuasicategory (K.cotensor Δ[1] A).obj A
  let := K.functorSpaceQuasicategory X (K.cotensor Δ[1] A).obj
  exact (K.cotensor Δ[1] A).genericArrowPasting_comp_mapArrow X

end LeanFormalizations.InfinityCosmos
