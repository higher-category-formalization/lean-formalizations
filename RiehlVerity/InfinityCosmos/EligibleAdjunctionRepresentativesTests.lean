module

import LeanFormalizations.InfinityCosmos.EligibleAdjunctionComparison
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# A counit candidate that cannot extend to an adjunction

Take the projection of the walking arrow onto the point and the section
at the initial vertex. Their composite at the point is the identity.
A unit for the proposed adjunction would give an edge from the final
vertex to the initial one, so the subspace of eligible counits is empty.

We compare these spaces with their coherent nerve images in complete Segal spaces.
The tests concern U and C of [A2, §1][a2]. The test for maps out of the
point uses the closed unit as in `FiberedArrowRepresentativesTests`.

Mathlib APIs under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Closed unit][unit] by Kim Morrison, Bhavik Mehta, Daniel Carranza and
  Joël Riou (copyright 2020 Kim Morrison), [nerve edges][nerve] by Joël Riou
  (copyright 2022), [nerve quasicategories][qc] by Johan Commelin, Emily Riehl
  and Nick Ward (copyright 2024 Nick Ward).
* [Bicategory whiskering and unitors][bic] by Yuma Mizuno (copyright 2021),
  [adjunctions][adj] by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno).

[a2]: https://github.com/higher-category-formalization/directed-type-theory/blob/d63a8dfb6a436b5d542b22ddfd3334722b48b9c6/okf/phase2/06-adjunction/adjunction-lifts.md#L10-L26
[unit]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L221-L240
[nerve]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L186
[qc]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean#L27-L34
[bic]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61-L90
[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L87-L112
-/

open CategoryTheory Limits MonoidalCategory SimplicialCategory SSet
open SSet.HomotopyCategory (homMk)
open scoped Bicategory Simplicial

namespace LeanFormalizations.EligibleAdjunctionRepresentativesTests

open InfinityCosmos HomotopyTwoCategory Quasicategories

noncomputable section

private def point : QCat.{0} :=
  ⟨𝟙_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2
    ⟨innerFibrations.of_isIso _⟩⟩

private def interval : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩

private abbrev i : nerve (Fin 2) ≅ sHom point interval :=
  (MonoidalClosed.unitNatIso (C := SSet)).app (nerve (Fin 2))

private abbrev x : (nerve (Fin 2)) _⦋0⦌ := nerveEquiv.symm 0
private abbrev y : (nerve (Fin 2)) _⦋0⦌ := nerveEquiv.symm 1

private abbrev pick (z : (nerve (Fin 2)) _⦋0⦌) : of point ⟶ of interval :=
  ofHom ((homEquiv' point interval).symm (i.hom.app _ z))

private abbrev p : of interval ⟶ of point :=
  ofHom (ObjectProperty.homMk (CartesianMonoidalCategory.isTerminalTensorUnit.from interval.obj))

private theorem unique (u : of point ⟶ of point) : u = 𝟙 (of point) := by
  change (show point ⟶ point from u) = 𝟙 point
  apply ObjectProperty.hom_ext
  exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

private theorem noReverse (c : pick y ⟶ pick x) : False := by
  have h := (mapHomotopyCategory i.inv).map (twoCellEquiv c)
  have he : ∀ z, i.inv.app _ (homEquiv' point interval (pick z)) = z := by
    intro z
    change i.inv.app _ (homEquiv' point interval ((homEquiv' point interval).symm _)) = _
    rw [Equiv.apply_symm_apply]
    change (i.hom ≫ i.inv).app _ z = z
    rw [i.hom_inv_id]
    rfl
  change HomotopyCategory.mk (i.inv.app _ (homEquiv' point interval (pick y))) ⟶
    HomotopyCategory.mk (i.inv.app _ (homEquiv' point interval (pick x))) at h
  rw [he, he] at h
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv e))

private theorem noUnit (η : 𝟙 (of interval) ⟶ p ≫ pick x) : False := by
  apply noReverse
  have h : pick y ≫ p ≫ pick x = pick x := by
    rw [← Category.assoc, unique (pick y ≫ p), Category.id_comp]
  exact (Bicategory.rightUnitor (pick y)).inv ≫ (pick y ◁ η) ≫ eqToHom h

private theorem noAdjunction : ¬ Nonempty (Bicategory.Adjunction p (pick x)) :=
  fun ⟨a⟩ => noUnit a.unit

local instance qHom (X Y : QCat.{0}) : (sHom X Y).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory X Y

private theorem representative {X Y : QCat.{0}} {u v : of X ⟶ of Y} (t : u ⟶ v) :
    ∃ e : (sHom X Y).Edge (homEquiv' X Y u) (homEquiv' X Y v), edgeTwoCell e = t := by
  obtain ⟨e, h⟩ := HomotopyTwoCategory.exists_edge t
  exact ⟨e, twoCellEquiv.injective ((twoCellEquiv_edgeTwoCell e).trans h)⟩

private theorem existsCounit :
    ∃ e : (sHom point point).Edge (homEquiv' point point (pick x ≫ p))
        (homEquiv' point point (𝟙 (of point))),
      edgeTwoCell e = eqToHom (unique (pick x ≫ p)) :=
  representative (eqToHom (unique (pick x ≫ p)))

private theorem eq_bot_of_no_vertices {Z : SSet} (A : Z.Subcomplex)
    (h : ∀ w : Z _⦋0⦌, w ∉ A.obj (Opposite.op ⦋0⦌)) : A = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro n v hv
  let z := SimplexCategory.const ⦋0⦌ n.unop 0
  exact (h _ (A.map z.op hv)).elim

private abbrev idI : of interval ⟶ of interval := 𝟙 (of interval)

/-- The identity adjunction gives actual vertices in both subspaces. -/
theorem identityVertices :
    (eligibleUnitRepresentatives idI idI : SSet).Nonempty ∧
    (eligibleCounitRepresentatives idI idI : SSet).Nonempty := by
  let a := Bicategory.Adjunction.id (of interval)
  obtain ⟨e, he⟩ := representative a.unit
  obtain ⟨d, hd⟩ := representative a.counit
  constructor
  · exact ⟨⟨_, (mem_eligibleUnitRepresentatives_iff idI idI e).mpr ⟨a, he.symm⟩⟩⟩
  · exact ⟨⟨_, (mem_eligibleCounitRepresentatives_iff idI idI d).mpr ⟨a, hd.symm⟩⟩⟩

/-- There are counit candidates but none can belong to an adjunction.
In particular the empty subspace is allowed in the fibration result. -/
theorem excludedCounits :
    (counitMappingFiber p (pick x)).Nonempty ∧
    eligibleCounitRepresentatives p (pick x) = ⊥ := by
  constructor
  · obtain ⟨e, _⟩ := existsCounit
    exact ⟨(cylinderMappingFiberVertexEquiv _ _).symm e⟩
  · apply eq_bot_of_no_vertices
    intro w hz
    obtain ⟨e, rfl⟩ := (cylinderMappingFiberVertexEquiv
      (homEquiv' point point (pick x ≫ p)) (homEquiv' point point (𝟙 (of point)))).symm.surjective w
    obtain ⟨a, _⟩ := (mem_eligibleCounitRepresentatives_iff p (pick x) e).mp hz
    exact (noAdjunction ⟨a⟩).elim

/-- Over this pair a family of counit candidates factors precisely for a
parameter with no vertices. -/
theorem noParameterizedCounit {B : SSet.{0}} (m : B ⟶ counitMappingFiber p (pick x)) :
    (∃ t : B ⟶ (eligibleCounitRepresentatives p (pick x) : SSet),
      t ≫ (eligibleCounitRepresentatives p (pick x)).ι = m) ↔ IsEmpty (B _⦋0⦌) := by
  rw [factors_eligibleCounitRepresentatives_iff]
  constructor
  · intro h
    refine ⟨fun b => ?_⟩
    obtain ⟨a, _⟩ := h b
    exact noAdjunction ⟨a⟩
  · intro h b
    exact (h.false b).elim

section Comparison

open CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance cssHom (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched
private abbrev N := coherentNerveCosmologicalFunctor.{0}.homotopyTwoFunctor

private abbrev nerveArrow {X Y : QCat.{0}} (a : of X ⟶ of Y) :
    of (E.obj X) ⟶ of (E.obj Y) := N.map a

private theorem loc (U V : QCat.{0}) : categoricalEquivalences (E.map U V) :=
  coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence U V

variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

private abbrev units :
    (eligibleUnitRepresentatives f g : SSet) ⟶
      (eligibleUnitRepresentatives (nerveArrow f) (nerveArrow g) : SSet) :=
  eligibleUnitRepresentativesMap E f g (loc X X) (loc X Y) (loc Y X) (loc Y Y)

private abbrev counits :
    (eligibleCounitRepresentatives f g : SSet) ⟶
      (eligibleCounitRepresentatives (nerveArrow f) (nerveArrow g) : SSet) :=
  eligibleCounitRepresentativesMap E f g (loc X X) (loc X Y) (loc Y X) (loc Y Y)

/-- The actual coherent nerve acts on both selected spaces by homotopy equivalences. -/
theorem nerveComparisons :
    HasSimplicialHomotopyInverse (units f g) ∧ HasSimplicialHomotopyInverse (counits f g) :=
  ⟨hasSimplicialHomotopyInverse_eligibleUnitRepresentativesMap E f g
      (loc X X) (loc X Y) (loc Y X) (loc Y Y),
    hasSimplicialHomotopyInverse_eligibleCounitRepresentativesMap E f g
      (loc X X) (loc X Y) (loc Y X) (loc Y Y)⟩

/-- The two images of the identity adjunction have actual representatives in CSS. -/
theorem nerveIdentityVertices :
    (eligibleUnitRepresentatives (nerveArrow idI) (nerveArrow idI) : SSet).Nonempty ∧
    (eligibleCounitRepresentatives (nerveArrow idI) (nerveArrow idI) : SSet).Nonempty := by
  obtain ⟨⟨u⟩, ⟨c⟩⟩ := identityVertices
  exact ⟨⟨(units idI idI).app _ u⟩, ⟨(counits idI idI).app _ c⟩⟩

/-- The candidate survives in CSS, while the inverse on the restricted space
would send any eligible representative back to the empty source. -/
theorem nerveExcludedCounits :
    (counitMappingFiber (nerveArrow p) (nerveArrow (pick x))).Nonempty ∧
    eligibleCounitRepresentatives (nerveArrow p) (nerveArrow (pick x)) = ⊥ := by
  obtain ⟨⟨c⟩, h⟩ := excludedCounits
  refine ⟨⟨(counitMappingFiberMap E p (pick x)).app _ c⟩, ?_⟩
  obtain ⟨r, _⟩ := (nerveComparisons p (pick x)).2
  apply eq_bot_of_no_vertices
  intro w hw
  obtain ⟨z, hz⟩ := r.app _ ⟨w, hw⟩
  rw [h] at hz
  exact hz

end Comparison

end

end LeanFormalizations.EligibleAdjunctionRepresentativesTests
