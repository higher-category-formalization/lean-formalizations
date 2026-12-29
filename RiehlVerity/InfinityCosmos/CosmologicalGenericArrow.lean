module

public import LeanFormalizations.InfinityCosmos.CosmologicalHomotopyTwoCategory
public import LeanFormalizations.InfinityCosmos.GenericArrow

import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryExponentials

/-!
# Cosmological functors preserve the generic arrow

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Corollary 3.5.7, proof, p. 86](https://math.jhu.edu/~eriehl/elements.pdf#page=100).
Preservation of cotensors in [Definition 1.3.1](https://math.jhu.edu/~eriehl/elements.pdf#page=42)
identifies the image evaluation with the chosen target evaluation. For the interval,
this identifies the endpoint restrictions and the edge representing
[the generic arrow (3.2.3)](https://math.jhu.edu/~eriehl/elements.pdf#page=82).
These are the cotensor and classifying cell used in
[the comma pullback (3.4.2)](https://math.jhu.edu/~eriehl/elements.pdf#page=90).

We use Mathlib's
[preservation of enriched composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L293-L306)
by Kim Morrison (copyright (c) 2021 Kim Morrison),
[enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L66-L84)
by Joël Riou (copyright (c) 2024 Joël Riou), and
[tensor and unitor identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Category.lean#L337-L354)
by Michael Jendrusch, Kim Morrison, Bhavik Mehta and Jakob von Raumer
(copyright (c) 2018 Michael Jendrusch).
The
[unit-hom equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
is by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou), and the
[interval vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L237-L247)
and [simplicial Yoneda naturality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L301-L310)
are by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison).
The [mapping of edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L113-L119)
is by Joël Riou and Arnoud van der Leer (copyright (c) 2025 Joël Riou), and the
[edge class comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L276-L288)
and [action on edge classes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L597-L605)
are by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and
Emily Riehl). The
[transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160)
and [action on arrow categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L349-L354)
are by Markus Himmel (copyright (c) 2020 Markus Himmel). The
[category of categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L69-L109)
is by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched MonoidalCategory SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u w

namespace LeanFormalizations.CosmologicalFunctor

open InfinityCosmos HomotopyTwoCategory
open SSet.HomotopyCategory (homMk)

noncomputable section

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
variable {K : InfinityCosmos C} {L : InfinityCosmos D} (F : CosmologicalFunctor K L)

/-- The image of the chosen cotensor is isomorphic to the chosen cotensor of the image. -/
def cotensorIso (W : SSet.{v}) (A : C) :
    F.enriched.obj (K.cotensor W A).obj ≅ (L.cotensor W (F.enriched.obj A)).obj := by
  let T := F.mapCotensor W A
  let U := L.cotensor W (F.enriched.obj A)
  change T.obj ≅ U.obj
  exact
    { hom := T.restrict U (𝟙 W)
      inv := U.restrict T (𝟙 W)
      hom_inv_id := by
        rw [← SimplicialCotensor.restrict_comp, Category.id_comp, SimplicialCotensor.restrict_id]
      inv_hom_id := by
        rw [← SimplicialCotensor.restrict_comp, Category.id_comp, SimplicialCotensor.restrict_id] }

/-- The comparison classifies the image of the evaluation under the enriched functor. -/
theorem cotensorIso_homEquiv_hom (W : SSet.{v}) (A : C) :
    (L.cotensor W (F.enriched.obj A)).homEquiv (F.enriched.obj (K.cotensor W A).obj)
      (F.cotensorIso W A).hom =
      (K.cotensor W A).eval ≫ F.enriched.map (K.cotensor W A).obj A := by
  rw [SimplicialCotensor.homEquiv_apply]
  change _ ≫ eHomWhiskerRight SSet.{v} ((F.mapCotensor W A).restrict
    (L.cotensor W (F.enriched.obj A)) (𝟙 W)) _ = _
  rw [SimplicialCotensor.eval_restrict, Category.id_comp]
  rfl

private theorem eHomEquiv_underlyingFunctor_map {X Y : C} (f : X ⟶ Y) :
    eHomEquiv SSet.{v} ((underlyingFunctor F.enriched).map f) =
      eHomEquiv SSet.{v} f ≫ F.enriched.map X Y := by
  change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm _) = _
  exact Equiv.apply_symm_apply _ _

private theorem map_eHomWhiskerRight {X Y Z : C} (f : X ⟶ Y) :
    F.enriched.map Y Z ≫ eHomWhiskerRight SSet.{v} ((underlyingFunctor F.enriched).map f)
      (F.enriched.obj Z) =
      eHomWhiskerRight SSet.{v} f Z ≫ F.enriched.map X Z := by
  simp only [eHomWhiskerRight, F.eHomEquiv_underlyingFunctor_map, Category.assoc,
    F.enriched.map_comp, whiskerRight_comp_tensorHom_assoc, leftUnitor_inv_comp_tensorHom_assoc]
  rfl

/-- The comparison sends the family classified by `h` to its image under the enriched hom map. -/
theorem cotensorIso_homEquiv (W : SSet.{v}) (A : C) {X : C} (h : X ⟶ (K.cotensor W A).obj) :
    (L.cotensor W (F.enriched.obj A)).homEquiv (F.enriched.obj X)
      ((underlyingFunctor F.enriched).map h ≫ (F.cotensorIso W A).hom) =
      (K.cotensor W A).homEquiv X h ≫ F.enriched.map X A := by
  let h' : F.enriched.obj X ⟶ F.enriched.obj (K.cotensor W A).obj :=
    (underlyingFunctor F.enriched).map h
  change (L.cotensor W (F.enriched.obj A)).homEquiv (F.enriched.obj X) (h' ≫ _) = _
  rw [SimplicialCotensor.homEquiv_apply, eHomWhiskerRight_comp, ← Category.assoc,
    ← SimplicialCotensor.homEquiv_apply, F.cotensorIso_homEquiv_hom, Category.assoc]
  have precomp : F.enriched.map (K.cotensor W A).obj A ≫
      eHomWhiskerRight SSet.{v} h' (F.enriched.obj A) =
        eHomWhiskerRight SSet.{v} h A ≫ F.enriched.map X A := F.map_eHomWhiskerRight h
  rw [precomp, ← Category.assoc, ← SimplicialCotensor.homEquiv_apply]

/-- The interval comparison commutes with restriction to either chosen vertex. -/
theorem cotensorIso_hom_intervalEndpoint (A : C) (i : Fin 2) :
    (F.cotensorIso Δ[1] A).hom ≫ (L.cotensor Δ[1] (F.enriched.obj A)).intervalEndpoint i =
      (underlyingFunctor F.enriched).map ((K.cotensor Δ[1] A).intervalEndpoint i) := by
  let T := K.cotensor Δ[1] A
  let U := L.cotensor Δ[1] (F.enriched.obj A)
  let p := T.intervalEndpoint i
  let h := (F.cotensorIso Δ[1] A).hom
  have ev := congrArg (fun m : (Δ[1] : SSet.{v}) ⟶ sHom (F.enriched.obj T.obj) (F.enriched.obj A) ↦
    m.app _ (stdSimplex.obj₀Equiv.symm i)) (F.cotensorIso_homEquiv_hom Δ[1] A)
  change (U.homEquiv (F.enriched.obj T.obj) h).app _ (stdSimplex.obj₀Equiv.symm i) =
    (F.enriched.map T.obj A).app _ (T.eval.app _ (stdSimplex.obj₀Equiv.symm i)) at ev
  rw [U.homEquiv_app_interval_vertex, T.eval_app_interval_vertex] at ev
  apply (homEquiv' (F.enriched.obj T.obj) (F.enriched.obj A)).injective
  exact ev.trans (congrArg (sHom (F.enriched.obj T.obj) (F.enriched.obj A)).unitHomEquiv
    (F.eHomEquiv_underlyingFunctor_map p)).symm

/-- The actual image of the generic two-cell agrees with the target generic two-cell whiskered
by the interval comparison. Equality in the arrow category includes transport of the endpoints. -/
theorem map_genericArrow (A : C) :
    Arrow.mk (F.homotopyTwoFunctor.map₂ (K.genericArrow A)) =
      Arrow.mk (ofHom (F.cotensorIso Δ[1] A).hom ◁ L.genericArrow (F.enriched.obj A)) := by
  let T := K.cotensor Δ[1] A
  let U := L.cotensor Δ[1] (F.enriched.obj A)
  let h := (F.cotensorIso Δ[1] A).hom
  let e := homFunctorIso (F.enriched.obj T.obj) (F.enriched.obj A)
  change (Arrow.mk (F.homotopyTwoFunctor.map₂ (K.genericArrow A)) :
    Arrow (of (F.enriched.obj T.obj) ⟶ of (F.enriched.obj A))) =
      Arrow.mk (ofHom h ◁ L.genericArrow (F.enriched.obj A))
  suffices he : (homFunctor (F.enriched.obj T.obj) (F.enriched.obj A)).mapArrow.obj
      (Arrow.mk (F.homotopyTwoFunctor.map₂ (K.genericArrow A))) =
      (homFunctor (F.enriched.obj T.obj) (F.enriched.obj A)).mapArrow.obj
        (Arrow.mk (ofHom h ◁ L.genericArrow (F.enriched.obj A))) by
    have he' := congrArg e.inv.toFunctor.mapArrow.obj he
    change (homFunctor (F.enriched.obj T.obj) (F.enriched.obj A) ⋙ e.inv.toFunctor).mapArrow.obj _ =
      (homFunctor (F.enriched.obj T.obj) (F.enriched.obj A) ⋙ e.inv.toFunctor).mapArrow.obj _ at he'
    have hComp : homFunctor (F.enriched.obj T.obj) (F.enriched.obj A) ⋙ e.inv.toFunctor = 𝟭 _ :=
      congrArg Cat.Hom.toFunctor e.hom_inv_id
    simpa only [hComp, Functor.mapArrow_obj, Functor.id_map, Arrow.mk_eq] using he'
  have hImage := congrArg (fun J ↦ J.mapArrow.obj (Arrow.mk (K.genericArrow A)))
    (F.homotopyTwoFunctor_mapFunctor_comp_homFunctor T.obj A)
  change (homFunctor (F.enriched.obj T.obj) (F.enriched.obj A)).mapArrow.obj
      (Arrow.mk (F.homotopyTwoFunctor.map₂ (K.genericArrow A))) =
    Arrow.mk ((SSet.mapHomotopyCategory (F.enriched.map T.obj A)).map
      (twoCellEquiv T.genericArrow)) at hImage
  rw [hImage]
  change Arrow.mk ((SSet.mapHomotopyCategory (F.enriched.map T.obj A)).map
    (twoCellEquiv T.genericArrow)) = Arrow.mk (twoCellEquiv (X := F.enriched.obj T.obj)
      (Y := F.enriched.obj A) (ofHom h ◁ L.genericArrow (F.enriched.obj A)))
  rw [L.twoCellEquiv_whiskerLeft_genericArrow, T.twoCellEquiv_genericArrow,
    SSet.mapHomotopyCategory_map_homMk]
  refine SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk _ _ ?_
  change (T.genericArrowEdge.map (F.enriched.map T.obj A)).edge = (U.familyEdge h).edge
  rw [Edge.map_edge, T.genericArrowEdge_edge, T.homEquiv_id_eq_eval,
    ← SSet.yonedaEquiv_comp, U.familyEdge_edge, F.cotensorIso_homEquiv_hom]

end

end LeanFormalizations.CosmologicalFunctor
