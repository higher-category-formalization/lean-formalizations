module

public import RiehlVerity.InfinityCosmos.CommaPointCriterion
public import RiehlVerity.Quasicategories.PointSliceComma
public import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
public import LeanFormalizations.Quasicategories.FinalObjectCriteria
import all RiehlVerity.Quasicategories.PointSliceComma

/-!
# Terminal elements and final vertices

[Riehl–Verity, *Elements*, Digression 4.3.14, p.117](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=131).

The native comma uses (target, source). Paste its defining square with
the product square for the point and identity, then forget to simplicial
sets along the created pullback. The resulting square and the one from
D.6.6 both exhibit arrows with target t. Their comparison keeps the free
source. Thus the adjunction criterion 4.3.13 passes to the ordinary
slice projection, and the final-object criteria of Cisinski 4.3.11 give
the lifting and last-vertex formulations.

Mathlib [pasting](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L189-L202),
[product square](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L338-L350)
and [preservation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L794-L801)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
[Cancellation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L399-L405)
by Andrew Yang, Joël Riou and Aras Ergus (copyright 2022 Andrew Yang).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.InfinityCosmos.TerminalSlice
open Quasicategories HomotopyTwoCategory
open MorphismProperty
local notation "K" => quasicategoryInfinityCosmos
noncomputable section

/-- The standard simplex on one vertex in the native cosmos. -/
abbrev point : QCat.{u} :=
  ⟨Δ[0], (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).mpr
    ⟨innerFibrations.of_isIso _⟩⟩

/-- Its terminal universal property. -/
def pt : IsTerminal point.{u} :=
  IsTerminal.ofUniqueHom (fun Q ↦ ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from Q.obj))
    (fun _ _ ↦ ObjectProperty.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _))

variable (A : QCat.{u}) (t : A.obj _⦋0⦌)
local notation "a" => (SSet.const t : Δ[0] ⟶ A.obj)

/-- The functor selecting a vertex. -/
abbrev pick : point ⟶ A := ObjectProperty.homMk a

local notation "T" => (quasicategoryInfinityCosmos.cotensor Δ[1] A)
private theorem endpoint (i : Fin 2) :
    ((T).intervalEndpoint i).hom = arrowEndpoint A.obj i := by
  suffices h : (T).intervalEndpoint i =
      ObjectProperty.homMk (X := (T).obj) (Y := A) (arrowEndpoint A.obj i) from
    congrArg (fun f ↦ f.hom) h
  apply (homEquiv' (T).obj A).injective
  rw [← (T).eval_app_interval_vertex]
  rfl

local notation "w" => commaToInterval K (𝟙 A) (pick A t)
local notation "q" => commaP1 K (𝟙 A) (pick A t)
local notation "d" => commaP0 K (𝟙 A) (pick A t)

private theorem square : IsPullback (w).hom (q).hom (arrowEndpoint A.obj 1) a := by
  let : HasBinaryProducts QCat.{u} := SimplicialBinaryProduct.hasBinaryProducts K
  have h : IsPullback w q ((T).intervalEndpoint 1) (pick A t) := by
    have s := (comma_isPullback K (𝟙 A) (pick A t)).paste_horiz
      (IsPullback.of_prod_fst_with_id (pick A t) A)
    erw [prod.lift_fst, commaProjection_eq_prod_lift K (𝟙 A) (pick A t), prod.lift_fst] at s
    exact s.flip
  let F : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
  let : CreatesLimit (cospan ((T).intervalEndpoint 1) (pick A t)) F :=
    QCat.createsPullbackOfIsofibration _ _ (isofibration_intervalEndpoint K A 1)
  let : HasLimit (cospan ((T).intervalEndpoint 1) (pick A t) ⋙ F) :=
    hasLimit_of_iso (cospanCompIso F _ _).symm
  have s := F.map_isPullback h
  change IsPullback (w).hom (q).hom ((T).intervalEndpoint 1).hom a at s
  rw [endpoint] at s
  exact s

private theorem source : (w).hom ≫ arrowEndpoint A.obj 0 = (d).hom := by
  have h := commaToInterval_endpoint_zero K (𝟙 A) (pick A t)
  erw [Category.comp_id] at h
  rw [← endpoint]
  exact congrArg (fun f ↦ f.hom) h

/-- D.6.6 with the specific comma object chosen by the native quasicategory cosmos. -/
theorem comparison :
    ∃ f : leftJoinExtensions a ⟶ (comma K (𝟙 A) (pick A t)).obj,
      categoricalEquivalences f ∧ f ≫ (d).hom = leftJoinExtensionsProjection a := by
  let : A.obj.Quasicategory := A.property
  let e := (PointSlice.overSquare t).isoPullback
  let k := (square A t).isoPullback
  refine ⟨PointSlice.over t ≫ e.hom ≫ k.inv,
    categoricalEquivalences.comp_mem _ _ (PointSlice.over_equivalence t)
      (categoricalEquivalences.of_isIso (e ≪≫ k.symm).hom), ?_⟩
  have h : k.hom ≫ pullback.fst (arrowEndpoint A.obj 1) a ≫ arrowEndpoint A.obj 0 = (d).hom := by
    erw [← Category.assoc, show k.hom ≫ _ = (w).hom from (square A t).isoPullback_hom_fst,
      source]
  erw [← h, Category.assoc (PointSlice.over t) (e.hom ≫ k.inv),
    Category.assoc e.hom k.inv, Iso.inv_hom_id_assoc]
  erw [PointSlice.over_free, PointSlice.over_projection]

/-- A point is right adjoint to the unique functor precisely when the
overcategory projection is a trivial fibration. -/
theorem terminal_iff :
    IsTerminalElement pt (ofHom (pick A t)) ↔
      (monomorphisms SSet.{u}).rlp (leftJoinExtensionsProjection a) := by
  let : A.obj.Quasicategory := A.property
  obtain ⟨f, hf, h⟩ := comparison A t
  refine (CommaPointCriterion.terminal_iff K pt (pick A t)).trans ?_
  refine (and_iff_right (CommaLeftSection.isofibration_p₀ K (pick A t) (𝟙 A))).trans ?_
  refine (QCat.categoricalEquivalences_iff_representable d).symm.trans ?_
  refine (categoricalEquivalences.precomp_iff f (d).hom hf).symm.trans ?_
  rw [h]
  exact (finalObjectCriteria_tfae t).out 4 3

/-- Joyal's sphere-filling test at the last vertex. -/
theorem terminal_iff_final :
    IsTerminalElement pt (ofHom (pick A t)) ↔ IsFinal A.obj t :=
  (terminal_iff A t).trans (isFinal_iff_rlp_leftJoinExtensionsProjection t).symm

end

end LeanFormalizations.InfinityCosmos.TerminalSlice
