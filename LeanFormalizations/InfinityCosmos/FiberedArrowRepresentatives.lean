module

public import LeanFormalizations.InfinityCosmos.ArrowClassification
public import LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Fibered isomorphisms of parallel arrow representatives

Riehl–Verity, [*Elements of ∞-Category Theory*, Exercise 3.2.i(ii)–(iii)](https://math.jhu.edu/~eriehl/elements.pdf#page=86).
An edge in a functor space determines a map into the chosen interval cotensor
with the prescribed endpoints. Two such edges represent the same 2-cell
exactly when their arrow vertices are isomorphic over the endpoint identities,
when their cotensor maps are fibered isomorphic, and when their vertices
belong to the same component of the strict endpoint fiber.

The encoding uses Mathlib's [simplicial Yoneda equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L302-L345)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021
Kim Morrison), and [currying from the tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L452-L477)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright (c)
2020 Kim Morrison). The proof uses [arrow object equality and endpoint transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L91-L145)
by Markus Himmel (copyright (c) 2020 Markus Himmel), [equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton), and
[simplicial connected components](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/PiZero.lean#L40-L108)
by Joël Riou (copyright (c) 2026 Joël Riou).
All rights reserved. Mathlib is licensed under Apache-2.0 (see
`LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched MonoidalClosed SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories
open SSet.HomotopyCategory (homMk)

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {X A : C} {f g : of X ⟶ of A}
variable (K : InfinityCosmos C)

local notation "Q" => sHom X A
local notation "x" => homEquiv' X A f
local notation "y" => homEquiv' X A g
local notation "T" => K.cotensor Δ[1] A
local notation "p₀" => ofHom (SimplicialCotensor.intervalEndpoint T 0)
local notation "p₁" => ofHom (SimplicialCotensor.intervalEndpoint T 1)

/-- The native 2-cell represented by an actual edge of the functor space. -/
def edgeTwoCell (e : (Q).Edge x y) : f ⟶ g :=
  twoCellEquiv.symm (homMk e)

/-- The edge 2-cell corresponds to the homotopy class of the actual edge. -/
@[simp]
theorem twoCellEquiv_edgeTwoCell (e : (Q).Edge x y) :
    twoCellEquiv (edgeTwoCell e) = homMk e :=
  Equiv.apply_symm_apply _ _

/-- Encode an edge as a map into the chosen cotensor of the target by the interval. -/
def encodeArrowEdge (e : (Q).Edge x y) : X ⟶ (T).obj :=
  ((T).homEquiv X).symm (SSet.yonedaEquiv.symm e.edge)

/-- The family classified by the encoded map is the original representing simplex. -/
theorem homEquiv_encodeArrowEdge (e : (Q).Edge x y) :
    (T).homEquiv X (encodeArrowEdge K e) = SSet.yonedaEquiv.symm e.edge :=
  Equiv.apply_symm_apply _ _

private theorem familyEdge_encodeArrowEdge_edge (e : (Q).Edge x y) :
    ((T).familyEdge (encodeArrowEdge K e)).edge = e.edge := by
  exact ((T).familyEdge_edge (encodeArrowEdge K e)).trans
    ((congrArg SSet.yonedaEquiv (homEquiv_encodeArrowEdge K e)).trans
      (Equiv.apply_symm_apply _ _))

/-- Restriction at vertex zero gives the prescribed source 1-cell. -/
theorem encodeArrowEdge_endpoint_zero (e : (Q).Edge x y) :
    ofHom (encodeArrowEdge K e) ≫ p₀ = f := by
  apply (homEquiv' X A).injective
  exact ((T).familyEdge (encodeArrowEdge K e)).src_eq.symm.trans
    ((congrArg ((Q).δ 1) (familyEdge_encodeArrowEdge_edge K e)).trans e.src_eq)

/-- Restriction at vertex one gives the prescribed target 1-cell. -/
theorem encodeArrowEdge_endpoint_one (e : (Q).Edge x y) :
    ofHom (encodeArrowEdge K e) ≫ p₁ = g := by
  apply (homEquiv' X A).injective
  exact ((T).familyEdge (encodeArrowEdge K e)).tgt_eq.symm.trans
    ((congrArg ((Q).δ 0) (familyEdge_encodeArrowEdge_edge K e)).trans e.tgt_eq)

/-- The simplicial cotensor comparison sends the encoded map to the actual arrow vertex. -/
theorem homIso_encodeArrowEdge_vertex (e : (Q).Edge x y) :
    ((T).homIso X).hom.app _ (homEquiv' X (T).obj (encodeArrowEdge K e)) =
      arrowVertexOfEdge e := by
  have h := homEquiv_encodeArrowEdge K e
  change uncurry' ((𝟙 _) ≫ eHomEquiv SSet.{v} (encodeArrowEdge K e) ≫ ((T).homIso X).hom) =
    SSet.yonedaEquiv.symm e.edge at h
  rw [Category.id_comp] at h
  rw [arrowVertexOfEdge_eq, ← h, curry'_uncurry']
  rfl

private theorem edgeTwoCell_transport {f' g' : of X ⟶ of A}
    (hf : f = f') (hg : g = g') (e : (Q).Edge x y)
    (e' : (Q).Edge (homEquiv' X A f') (homEquiv' X A g')) (h : e.edge = e'.edge) :
    eqToHom hf.symm ≫ edgeTwoCell e ≫ eqToHom hg = edgeTwoCell e' := by
  subst f' g'
  rw [Edge.ext h]
  simp

/-- Pasting the encoded edge with the generic arrow recovers its 2-cell after
transporting along the source and target computations. -/
theorem encodeArrowEdge_genericArrow (e : (Q).Edge x y) :
    eqToHom (encodeArrowEdge_endpoint_zero K e).symm ≫
      (ofHom (encodeArrowEdge K e) ◁ K.genericArrow A) ≫ eqToHom (encodeArrowEdge_endpoint_one K e) =
      edgeTwoCell e := by
  have h : ofHom (encodeArrowEdge K e) ◁ K.genericArrow A =
      edgeTwoCell ((T).familyEdge (encodeArrowEdge K e)) := by
    apply twoCellEquiv.injective
    exact (twoCellEquiv_whiskerLeft_genericArrow K (encodeArrowEdge K e)).trans
      (twoCellEquiv_edgeTwoCell _).symm
  rw [h]
  exact edgeTwoCell_transport (encodeArrowEdge_endpoint_zero K e)
    (encodeArrowEdge_endpoint_one K e) _ e (familyEdge_encodeArrowEdge_edge K e)

private theorem genericArrowPasting_obj_encodeArrowEdge (e : (Q).Edge x y) :
    ((T).genericArrowPasting X).obj (ofHom (encodeArrowEdge K e)) = Arrow.mk (edgeTwoCell e) := by
  refine ((T).genericArrowPasting_obj X (ofHom (encodeArrowEdge K e))).trans ?_
  refine (Arrow.mk_eq_mk_iff _ _).mpr
    ⟨encodeArrowEdge_endpoint_zero K e, encodeArrowEdge_endpoint_one K e, ?_⟩
  change (ofHom (encodeArrowEdge K e) ◁ K.genericArrow A) = _
  rw [← encodeArrowEdge_genericArrow K e]
  simp

/-- An isomorphism of two arrow vertices over the identities of the prescribed endpoints. -/
def ArrowVertexIsoOverId (e d : (Q).Edge x y) : Prop :=
  ∃ j : SSet.HomotopyCategory.mk (arrowVertexOfEdge e) ≅
      SSet.HomotopyCategory.mk (arrowVertexOfEdge d),
    (mapHomotopyCategory (arrowEndpoint Q 0)).mapIso j =
      eqToIso (congrArg SSet.HomotopyCategory.mk
        ((arrowVertexOfEdge_endpoint_zero e).trans (arrowVertexOfEdge_endpoint_zero d).symm)) ∧
    (mapHomotopyCategory (arrowEndpoint Q 1)).mapIso j =
      eqToIso (congrArg SSet.HomotopyCategory.mk
        ((arrowVertexOfEdge_endpoint_one e).trans (arrowVertexOfEdge_endpoint_one d).symm))

include K in
/-- Parallel edges represent the same 2-cell exactly when their actual arrow vertices
are isomorphic over both endpoint identities. -/
theorem edgeTwoCell_eq_iff_arrowVertexIsoOverId (e d : (Q).Edge x y) :
    edgeTwoCell e = edgeTwoCell d ↔ ArrowVertexIsoOverId e d := by
  let := K.functorSpaceQuasicategory X A
  exact (twoCellEquiv.symm.apply_eq_iff_eq).trans (homMk_eq_iff_exists_arrowIso_over_id e d)

/-- Parallel edges represent the same 2-cell exactly when their encodings are related
by an invertible 2-cell whose whiskerings with the two restrictions are identities. -/
theorem edgeTwoCell_eq_iff_arrowFiberedIso (e d : (Q).Edge x y) :
    edgeTwoCell e = edgeTwoCell d ↔
      ArrowFiberedIso K X A (ofHom (encodeArrowEdge K e)) (ofHom (encodeArrowEdge K d)) := by
  refine Iff.trans ?_ (arrowFiberedIso_iff_genericArrowPasting_obj_eq K X A).symm
  rw [genericArrowPasting_obj_encodeArrowEdge, genericArrowPasting_obj_encodeArrowEdge]
  exact ⟨congrArg Arrow.mk, fun h ↦ Arrow.mk_injective f g h⟩

/-- The component of the strict mapping fiber containing the vertex of an actual edge. -/
def edgeComponent (e : (Q).Edge x y) : π₀ (cylinderMappingFiber x y) :=
  π₀.mk ((cylinderMappingFiberVertexEquiv x y).symm e)

include K in
/-- Components of the strict mapping fiber from `f` to `g` give native 2-cells. -/
def strictMappingComponentsTwoCellEquiv (f g : of X ⟶ of A) :
    π₀ (cylinderMappingFiber (homEquiv' X A f) (homEquiv' X A g)) ≃ (f ⟶ g) :=
  let := K.functorSpaceQuasicategory X A
  (cylinderMappingFiberComponentsEquiv _ _).trans twoCellEquiv.symm

/-- The component of every actual edge maps to the 2-cell it represents. -/
@[simp]
theorem strictMappingComponentsTwoCellEquiv_edgeComponent (e : (Q).Edge x y) :
    strictMappingComponentsTwoCellEquiv K f g (edgeComponent e) = edgeTwoCell e := by
  simp only [strictMappingComponentsTwoCellEquiv, edgeComponent, Equiv.trans_apply,
    cylinderMappingFiberComponentsEquiv_mk, Equiv.apply_symm_apply, edgeTwoCell]

include K in
/-- Parallel edges represent the same 2-cell exactly when their vertices lie in the same
component of the strict mapping fiber. -/
theorem edgeTwoCell_eq_iff_edgeComponent_eq (e d : (Q).Edge x y) :
    edgeTwoCell e = edgeTwoCell d ↔ edgeComponent e = edgeComponent d := by
  rw [← (strictMappingComponentsTwoCellEquiv K f g).apply_eq_iff_eq]
  simp only [strictMappingComponentsTwoCellEquiv_edgeComponent]

end

end LeanFormalizations.InfinityCosmos
