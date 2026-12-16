module

import LeanFormalizations.InfinityCosmos.FiberedArrowRepresentatives
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Two different parallel representatives in the quasicategory cosmos

Take maps from the point into the nerve of the walking parallel pair.
The two endpoints are distinct. Both nonidentity edges have these same
endpoints, yet they cannot give fibered isomorphic maps into the interval
cotensor. Projection along the inverse unit isomorphism detects the difference.

[Riehl–Verity, Elements, Exercise 3.2.i(ii)–(iii)](https://math.jhu.edu/~eriehl/elements.pdf#page=86).
The choice of endpoint maps follows the walking-edge example in
`HomotopyTwoCategory.lean`. Mathlib APIs under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Walking parallel pair][parallel] by Kim Morrison and Markus Himmel
  (copyright 2018 Kim Morrison), [closed unit][unit] by Kim Morrison,
  Bhavik Mehta, Daniel Carranza and Joël Riou (copyright 2020 Kim Morrison).
* [Nerve edges][nerve] and [simplicial hom vertices][hom] by Joël Riou
  (copyright 2022 and 2024), [nerve quasicategories][qc] by Johan Commelin,
  Emily Riehl and Nick Ward (copyright 2024 Nick Ward).
* [Edge classes][classes] by Mario Carneiro, Emily Riehl and Joël Riou
  (copyright 2024 Mario Carneiro and Emily Riehl), [arrow objects][arrows]
  by Markus Himmel (copyright 2020).

[parallel]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Equalizers.lean#L59-L126
[unit]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L221-L240
[nerve]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L182-L226
[hom]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L59-L72
[qc]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean#L27-L34
[classes]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L278-L291
[arrows]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L87-L107
-/

open CategoryTheory Limits MonoidalCategory SimplicialCategory SSet
open SSet.HomotopyCategory (homMk)
open scoped Bicategory Simplicial

namespace LeanFormalizations.FiberedArrowRepresentativesTests

open InfinityCosmos HomotopyTwoCategory Quasicategories

noncomputable section

private def point : QCat.{0} :=
  ⟨𝟙_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2
    ⟨innerFibrations.of_isIso _⟩⟩

private def parallel : QCat.{0} := ⟨nerve WalkingParallelPair, inferInstance⟩

private abbrev i : nerve WalkingParallelPair ≅ sHom point parallel :=
  (MonoidalClosed.unitNatIso (C := SSet)).app (nerve WalkingParallelPair)

private abbrev x : (nerve WalkingParallelPair) _⦋0⦌ := nerveEquiv.symm WalkingParallelPair.zero
private abbrev y : (nerve WalkingParallelPair) _⦋0⦌ := nerveEquiv.symm WalkingParallelPair.one

private abbrev l : (nerve WalkingParallelPair).Edge x y := nerve.edgeMk WalkingParallelPairHom.left
private abbrev r : (nerve WalkingParallelPair).Edge x y := nerve.edgeMk WalkingParallelPairHom.right

private abbrev f : of point ⟶ of parallel :=
  ofHom ((homEquiv' point parallel).symm (i.hom.app _ x))
private abbrev g : of point ⟶ of parallel :=
  ofHom ((homEquiv' point parallel).symm (i.hom.app _ y))

private theorem endpoints_ne : f ≠ g := by
  intro h
  have hxy : i.hom.app _ x = i.hom.app _ y := (homEquiv' point parallel).symm.injective h
  have hinj : Function.Injective (i.hom.app (Opposite.op ⦋0⦌)) :=
    (mono_iff_injective _).mp inferInstance
  exact (by decide : WalkingParallelPair.zero ≠ WalkingParallelPair.one)
    (nerveEquiv.symm.injective (hinj hxy))

private def represent (a : (nerve WalkingParallelPair).Edge x y) :
    (sHom point parallel).Edge (homEquiv' point parallel f) (homEquiv' point parallel g) :=
  Edge.mk (a.map i.hom).edge
    ((a.map i.hom).src_eq.trans ((homEquiv' point parallel).apply_symm_apply _).symm)
    ((a.map i.hom).tgt_eq.trans ((homEquiv' point parallel).apply_symm_apply _).symm)

private theorem left_ne_right : homMk l ≠ homMk r := by
  intro h
  have t : homMk l ≫ homMk (nerve.edgeMk (𝟙 WalkingParallelPair.one)) = homMk r := by
    simp [HomotopyCategory.homMk_id, h]
  have u := (nerve.nonempty_compStruct_iff WalkingParallelPairHom.left
    (𝟙 WalkingParallelPair.one) WalkingParallelPairHom.right).mp
    (ArrowHomotopyComparison.compStruct_of_homMk_comp_eq t)
  rw [Category.comp_id] at u
  cases u

private theorem recover (a : (nerve WalkingParallelPair).Edge x y) :
    Arrow.mk (homMk ((represent a).map i.inv)) = Arrow.mk (homMk a) := by
  apply SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    ((represent a).map i.inv).toTruncated a.toTruncated
  change (i.hom ≫ i.inv).app _ a.edge = a.edge
  rw [i.hom_inv_id]
  rfl

private theorem represented_ne : homMk (represent l) ≠ homMk (represent r) := by
  intro h
  apply left_ne_right
  apply Arrow.mk_injective
  rw [← recover, ← recover, ← mapHomotopyCategory_map_homMk,
    ← mapHomotopyCategory_map_homMk, h]

private abbrev K := quasicategoryInfinityCosmos.{0}
private abbrev T := K.cotensor Δ[1] parallel

/-- The cotensor vertex recovers the original edge with its ordered endpoints.
Pasting with the generic arrow recovers its class. -/
theorem readBack (a : (nerve WalkingParallelPair).Edge x y) :
    let e := represent a
    let u := encodeArrowEdge K e
    f ≠ g ∧
    ofHom u ≫ ofHom (T.intervalEndpoint 0) = f ∧
    ofHom u ≫ ofHom (T.intervalEndpoint 1) = g ∧
    (T.homIso point).hom.app _ (homEquiv' point T.obj u) = arrowVertexOfEdge e ∧
    eqToHom (encodeArrowEdge_endpoint_zero K e).symm ≫
      (ofHom u ◁ K.genericArrow parallel) ≫ eqToHom (encodeArrowEdge_endpoint_one K e) =
        twoCellEquiv.symm (homMk e) := by
  intro e u
  exact ⟨endpoints_ne, encodeArrowEdge_endpoint_zero K e, encodeArrowEdge_endpoint_one K e,
    homIso_encodeArrowEdge_vertex K e, encodeArrowEdge_genericArrow K e⟩

/-- The two nonidentity edges remain distinct in each of the three criteria. -/
theorem separated :
    let a := represent l
    let b := represent r
    ¬ ArrowVertexIsoOverId a b ∧
    ¬ ArrowFiberedIso K point parallel (ofHom (encodeArrowEdge K a)) (ofHom (encodeArrowEdge K b)) ∧
    edgeComponent a ≠ edgeComponent b := by
  intro a b
  have h : edgeTwoCell a ≠ edgeTwoCell b := by
    intro hab
    exact represented_ne (congrArg twoCellEquiv hab)
  exact ⟨mt (edgeTwoCell_eq_iff_arrowVertexIsoOverId K a b).mpr h,
    mt (edgeTwoCell_eq_iff_arrowFiberedIso K a b).mpr h,
    mt (edgeTwoCell_eq_iff_edgeComponent_eq K a b).mpr h⟩

/-- Each of the criteria follows from equality of the represented cells. -/
theorem sameCell (a b : (nerve WalkingParallelPair).Edge x y)
    (h : homMk (represent a) = homMk (represent b)) :
    ArrowVertexIsoOverId (represent a) (represent b) ∧
    ArrowFiberedIso K point parallel (ofHom (encodeArrowEdge K (represent a)))
      (ofHom (encodeArrowEdge K (represent b))) ∧
    strictMappingComponentsTwoCellEquiv K f g (edgeComponent (represent a)) =
      edgeTwoCell (represent b) := by
  have he : edgeTwoCell (represent a) = edgeTwoCell (represent b) :=
    congrArg twoCellEquiv.symm h
  exact ⟨(edgeTwoCell_eq_iff_arrowVertexIsoOverId K _ _).mp he,
    (edgeTwoCell_eq_iff_arrowFiberedIso K _ _).mp he,
    (strictMappingComponentsTwoCellEquiv_edgeComponent K _).trans he⟩

end

end LeanFormalizations.FiberedArrowRepresentativesTests
