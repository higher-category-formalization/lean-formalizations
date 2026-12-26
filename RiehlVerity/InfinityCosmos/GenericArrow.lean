module

public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryBinaryProduct
public import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# The generic arrow of an interval cotensor

Riehl–Verity, [*Elements of ∞-Category Theory*, Lemma 3.2.2 and (3.2.3)–(3.2.4)](https://math.jhu.edu/~eriehl/elements.pdf#page=82).
The identity on the interval cotensor corresponds to its evaluation. The image of
the standard interval edge under this evaluation defines the generic two-cell
between restriction at zero and restriction at one. Whiskering by a map into the
cotensor gives the homotopy class of the edge classified by that map.

The endpoint computation uses Mathlib's
[constant simplicial maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Basic.lean#L50-L58)
by Johan Commelin, Kim Morrison and Adam Topaz (copyright (c) 2021 Kim Morrison),
and the [interval vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L237-L247)
and [simplicial Yoneda naturality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L307-L310)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison).
The [unit-hom equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
is by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou).
The [enriched composition and precomposition formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L55-L74)
and [identification of ordinary maps with vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L63-L66)
are by Joël Riou (copyright (c) 2024 Joël Riou).

The proof of the whiskering formula uses the
[edge operations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L75-L128)
by Joël Riou and Arnoud van der Leer (copyright (c) 2025 Joël Riou),
[edge classes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L568-L570)
and [their functoriality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L597-L604)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and Emily Riehl),
the [bicategorical precomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L462-L468)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno), and the
[arrow object constructor and its injectivity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L74-L98)
by Markus Himmel (copyright (c) 2020 Markus Himmel). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.SimplicialCotensor

open HomotopyTwoCategory
open SSet.HomotopyCategory (homMk)
open Quasicategories.ArrowHomotopyComparison (intervalEdge)

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A X : C}
variable (T : SimplicialCotensor (Δ[1] : SSet.{v}) A)

/-- Restriction of the interval cotensor along vertex `i`. -/
def intervalEndpoint (i : Fin 2) : T.obj ⟶ A :=
  T.restrict (unit A) (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The cotensor universal element is the family classified by the identity. -/
theorem homEquiv_id_eq_eval : T.homEquiv T.obj (𝟙 T.obj) = T.eval := by
  simp [homEquiv_apply]

private theorem eHomEquiv_comp_eq {Y : C} (f : X ⟶ Y) (g : Y ⟶ A) :
    eHomEquiv SSet.{v} (f ≫ g) = eHomEquiv SSet.{v} g ≫ eHomWhiskerRight SSet.{v} f A := by
  rw [eHomEquiv_comp, eHomWhiskerRight]
  rfl

/-- The vertices of the cotensor evaluation are the actual restriction maps. -/
theorem eval_app_interval_vertex (i : Fin 2) :
    T.eval.app _ (stdSimplex.obj₀Equiv.symm i) =
      homEquiv' T.obj A (T.intervalEndpoint i) := by
  have h := T.eval_restrict (unit A) (SSet.const (stdSimplex.obj₀Equiv.symm i))
  change eId SSet.{v} A ≫ eHomWhiskerRight SSet.{v} (T.intervalEndpoint i) A =
    SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ T.eval at h
  rw [← eHomEquiv_id, ← eHomEquiv_comp_eq, Category.comp_id] at h
  exact (congrArg (SSet.unitHomEquiv (sHom T.obj A)) h).symm

/-- The family classified by a map into the interval cotensor has endpoints given by
postcomposing with the two restrictions. -/
theorem homEquiv_app_interval_vertex (f : X ⟶ T.obj) (i : Fin 2) :
    (T.homEquiv X f).app _ (stdSimplex.obj₀Equiv.symm i) =
      homEquiv' X A (f ≫ T.intervalEndpoint i) := by
  rw [homEquiv_apply]
  change (eHomWhiskerRight SSet.{v} f A).app _ (T.eval.app _ (stdSimplex.obj₀Equiv.symm i)) = _
  rw [T.eval_app_interval_vertex]
  exact (congrArg (SSet.unitHomEquiv (sHom X A))
    (eHomEquiv_comp_eq f (T.intervalEndpoint i))).symm

/-- The representing edge of the generic arrow, with source at zero and target at one. -/
def genericArrowEdge : (sHom T.obj A).Edge
    (homEquiv' T.obj A (T.intervalEndpoint 0)) (homEquiv' T.obj A (T.intervalEndpoint 1)) :=
  let e := intervalEdge.map T.eval
  Edge.mk e.edge (e.src_eq.trans (T.eval_app_interval_vertex 0))
    (e.tgt_eq.trans (T.eval_app_interval_vertex 1))

/-- The representing edge is the image of the identity of the cotensor under its universal
equivalence. -/
theorem genericArrowEdge_edge :
    T.genericArrowEdge.edge = SSet.yonedaEquiv (T.homEquiv T.obj (𝟙 T.obj)) := by
  rw [T.homEquiv_id_eq_eval]
  change T.eval.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v}))) = _
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The edge represented by the family classified by `f`, with its two restriction endpoints. -/
def familyEdge (f : X ⟶ T.obj) : (sHom X A).Edge
    (homEquiv' X A (f ≫ T.intervalEndpoint 0)) (homEquiv' X A (f ≫ T.intervalEndpoint 1)) :=
  let e := intervalEdge.map (T.homEquiv X f)
  Edge.mk e.edge (e.src_eq.trans (T.homEquiv_app_interval_vertex f 0))
    (e.tgt_eq.trans (T.homEquiv_app_interval_vertex f 1))

/-- The underlying simplex of the edge is the simplicial Yoneda image of the actual family. -/
theorem familyEdge_edge (f : X ⟶ T.obj) :
    (T.familyEdge f).edge = SSet.yonedaEquiv (T.homEquiv X f) := by
  change (T.homEquiv X f).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v}))) = _
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The native generic two-cell between the endpoint restrictions of an interval cotensor. -/
def genericArrow : ofHom (T.intervalEndpoint 0) ⟶ ofHom (T.intervalEndpoint 1) :=
  twoCellEquiv.symm (homMk T.genericArrowEdge)

/-- The generic two-cell is the homotopy class of the edge representing the universal element. -/
theorem twoCellEquiv_genericArrow :
    twoCellEquiv T.genericArrow = homMk T.genericArrowEdge :=
  Equiv.apply_symm_apply _ _

/-- Whiskering the generic arrow by `f` gives the class of the family classified by `f`,
with source and target at the two composites with the cotensor restrictions. -/
theorem twoCellEquiv_whiskerLeft_genericArrow [SSet.Quasicategory (sHom T.obj A)]
    (f : X ⟶ T.obj) :
    twoCellEquiv (ofHom f ◁ T.genericArrow) = homMk (T.familyEdge f) := by
  apply Arrow.mk_injective _ _
  have h := congrArg (fun F ↦ Arrow.mk (F.map T.genericArrow))
    (precomp_comp_homFunctor A f)
  change Arrow.mk (twoCellEquiv (ofHom f ◁ T.genericArrow)) =
    Arrow.mk ((SSet.mapHomotopyCategory (eHomWhiskerRight SSet.{v} f A)).map
      (twoCellEquiv T.genericArrow)) at h
  rw [h, T.twoCellEquiv_genericArrow, SSet.mapHomotopyCategory_map_homMk]
  have sameSimplex :
      (T.genericArrowEdge.map (eHomWhiskerRight SSet.{v} f A)).edge = (T.familyEdge f).edge := by
    rw [Edge.map_edge, T.genericArrowEdge_edge, T.homEquiv_id_eq_eval, T.familyEdge_edge,
      homEquiv_apply, SSet.yonedaEquiv_comp]
  -- The edge reconstructed from a single simplex has its ordered faces as endpoints.
  have reconstruct {Q : SSet.{v}} {a b : Q _⦋0⦌} (e : Q.Edge a b) :
      Arrow.mk (homMk e) = Arrow.mk (homMk (Edge.mk' e.edge)) := by
    rcases e with ⟨s, hs, ht⟩
    subst a b
    rfl
  calc
    _ = Arrow.mk (homMk (Edge.mk' (T.genericArrowEdge.map
        (eHomWhiskerRight SSet.{v} f A)).edge)) := reconstruct _
    _ = Arrow.mk (homMk (Edge.mk' (T.familyEdge f).edge)) :=
      congrArg (fun s ↦ Arrow.mk (homMk (Edge.mk' s))) sameSimplex
    _ = _ := (reconstruct _).symm

end

end LeanFormalizations.InfinityCosmos.SimplicialCotensor

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory
open SSet.HomotopyCategory (homMk)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The generic arrow of the chosen interval cotensor of an object of an ∞-cosmos. -/
noncomputable def genericArrow (K : InfinityCosmos C) (A : C) :
    ofHom ((K.cotensor Δ[1] A).intervalEndpoint 0) ⟶
      ofHom ((K.cotensor Δ[1] A).intervalEndpoint 1) :=
  (K.cotensor Δ[1] A).genericArrow

/-- Whiskering the generic arrow in an ∞-cosmos gives the class of the classified family. -/
theorem twoCellEquiv_whiskerLeft_genericArrow (K : InfinityCosmos C) {X A : C}
    (f : X ⟶ (K.cotensor Δ[1] A).obj) :
    twoCellEquiv (ofHom f ◁ K.genericArrow A) = homMk ((K.cotensor Δ[1] A).familyEdge f) := by
  let := K.functorSpaceQuasicategory (K.cotensor Δ[1] A).obj A
  exact (K.cotensor Δ[1] A).twoCellEquiv_whiskerLeft_genericArrow f

end LeanFormalizations.InfinityCosmos
