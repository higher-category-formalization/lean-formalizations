module

public import RiehlVerity.InfinityCosmos.TerminalCriteria
public import LeanFormalizations.Quasicategories.RightExactInitialVertices
import all RiehlVerity.InfinityCosmos.BasedElements
import all RiehlVerity.InfinityCosmos.FamilyConeCategories
import all RiehlVerity.InfinityCosmos.TerminalSlice
import all RiehlVerity.InfinityCosmos.TerminalCriteria
import all RiehlVerity.Quasicategories.PointSliceComma
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
import LeanFormalizations.Quasicategories.KanFiberEquivalence
import LeanFormalizations.Quasicategories.MappingSpacesKan
import Mathlib.Tactic.TFAE

/-!
# Six criteria for an initial element

[Riehl–Verity, *Elements*, Exercise F.1.ii, p.553](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=567).

Work with the first vertex and outgoing arrows throughout. The native
comma projection is compared over the free target to the join undercategory.
For the converse implication from boundary fillers, pass from right to
left mapping spaces through the fixed-endpoint cylinder and use HTT 2.1.3.4
for the left fibration. This requires only a quasicategory.

Mathlib [pasting](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L189-L202)
and [preservation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L794-L801)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
[Cancellation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L399-L405)
by Andrew Yang, Joël Riou and Aras Ergus (copyright 2022 Andrew Yang).
[adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno).
[Equivalent conditions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/List/TFAE.lean#L54-L62)
by Johan Commelin and Simon Hudon (copyright 2018 Johan Commelin).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits Bicategory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial
universe u

namespace LeanFormalizations.InfinityCosmos.InitialCriteria
open Quasicategories HomotopyTwoCategory TerminalSlice MorphismProperty

local notation "K" => quasicategoryInfinityCosmos
variable (A : QCat.{u}) (t x : A.obj _⦋0⦌)
local notation "b" => pick A t
local notation "a" => (SSet.const t : Δ[0] ⟶ A.obj)
local notation "T" => (quasicategoryInfinityCosmos.cotensor Δ[1] A)
local notation "w" => commaToInterval K (pick A t) (𝟙 A)
local notation "q" => commaP0 K (pick A t) (𝟙 A)
local notation "d" => commaP1 K (pick A t) (𝟙 A)

private theorem square : IsPullback (w).hom (q).hom (arrowEndpoint A.obj 0) a := by
  let : HasBinaryProducts QCat.{u} := SimplicialBinaryProduct.hasBinaryProducts K
  have h : IsPullback w q ((T).intervalEndpoint 0) (pick A t) := by
    have s := (comma_isPullback K (pick A t) (𝟙 A)).paste_horiz
      (FamilyCones.snd_square (pick A t) A)
    erw [prod.lift_snd, commaProjection_eq_prod_lift K (pick A t) (𝟙 A), prod.lift_snd] at s
    exact s.flip
  let F : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
  let : CreatesLimit (cospan ((T).intervalEndpoint 0) (pick A t)) F :=
    QCat.createsPullbackOfIsofibration _ _ (isofibration_intervalEndpoint K A 0)
  let : HasLimit (cospan ((T).intervalEndpoint 0) (pick A t) ⋙ F) :=
    hasLimit_of_iso (cospanCompIso F _ _).symm
  have s := F.map_isPullback h
  change IsPullback (w).hom (q).hom ((T).intervalEndpoint 0).hom a at s
  rw [TerminalSlice.endpoint] at s
  exact s

private theorem target : (w).hom ≫ arrowEndpoint A.obj 1 = (d).hom := by
  have h := commaToInterval_endpoint_one K (pick A t) (𝟙 A)
  erw [Category.comp_id] at h
  rw [← TerminalSlice.endpoint]
  exact congrArg (fun f ↦ f.hom) h

/-- D.6.6 with the specific comma object chosen by the native quasicategory cosmos. -/
theorem comparison :
    ∃ f : joinExtensions a ⟶ (comma K (pick A t) (𝟙 A)).obj,
      categoricalEquivalences f ∧ f ≫ (d).hom = joinExtensionsProjection a := by
  let : A.obj.Quasicategory := A.property
  let e := (PointSlice.underSquare t).isoPullback
  let k := (square A t).isoPullback
  refine ⟨PointSlice.under t ≫ e.hom ≫ k.inv,
    categoricalEquivalences.comp_mem _ _ (PointSlice.under_equivalence t)
      (categoricalEquivalences.of_isIso (e ≪≫ k.symm).hom), ?_⟩
  have h : k.hom ≫ pullback.fst (arrowEndpoint A.obj 0) a ≫ arrowEndpoint A.obj 1 = (d).hom := by
    erw [← Category.assoc, show k.hom ≫ _ = (w).hom from (square A t).isoPullback_hom_fst,
      target]
  erw [← h, Category.assoc (PointSlice.under t) (e.hom ≫ k.inv),
    Category.assoc e.hom k.inv, Iso.inv_hom_id_assoc]
  erw [PointSlice.under_free, PointSlice.under_projection]

private theorem right :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace t x)) ↔
      IsWeaklyContractible (cylinderMappingFiber t x) := by
  let : A.obj.Quasicategory := A.property
  let := rightMappingSpace_kanComplex t x
  let := cylinderMappingFiber_kanComplex t x
  have hi : IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber t x)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber t x)
  exact (isWeaklyContractible_iff_rlp_monomorphisms _).symm.trans
    (isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map _ hi)

private theorem under (h : Quasicategories.IsInitial A.obj t) :
    (monomorphisms SSet.{u}).rlp (joinExtensionsProjection a) := by
  let : A.obj.Quasicategory := A.property
  apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers _
    (leftFibrations_joinExtensionsProjection a)
  intro z
  let y := SSet.yonedaEquiv z
  have e : (SSet.const y : Δ[0] ⟶ A.obj) = z := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← e]
  change (monomorphisms SSet.{u}).rlp (terminal.from (leftMappingSpace t y))
  let := leftMappingSpace_kanComplex t y
  let := cylinderMappingFiber_kanComplex t y
  have hi : IsIso (toKanHomotopyCategory.map (leftMappingSpaceToCylinderFiber t y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber t y)
  exact (isWeaklyContractible_iff_rlp_monomorphisms _).mp
    ((isWeaklyContractible_iff_of_isIso_toKanHomotopyCategory_map _ hi).mpr
      ((right A t y).mp ((isInitial_iff_rlp_monomorphisms_rightMappingSpace t).mp h y)))

local notation "u₀" => ofHom (pt.from A)
local notation "v" => ofHom b

private theorem component (h : IsInitialElement pt v) :
    ∃ ε : u₀ ≫ v ⟶ 𝟙 (of A), IsIso (v ◁ ε) := by
  have e : v ≫ u₀ ≫ v = ofHom (pt.from point) ≫ v := by
    rw [← Strict.assoc, show v ≫ u₀ = ofHom (pt.from point) from pt.hom_ext _ _]
  have f : v ≫ 𝟙 (of A) = v ≫ u₀ ≫ v := by
    rw [e, show ofHom (pt.from point) = 𝟙 (of point) from pt.hom_ext _ _,
      Strict.id_comp, Strict.comp_id]
  refine ⟨h.some.counit, BasedElements.isoOfUnique _ f.symm ?_⟩
  rw [e]
  exact (isInitialElement_iff K pt v).mp h _ _

/-- The six dual conditions of F.1.1 for an initial element of a quasicategory. -/
theorem tfae :
    List.TFAE [
      Nonempty (Bicategory.Adjunction v u₀),
      ∃ ε : u₀ ≫ v ⟶ 𝟙 (of A), IsIso (v ◁ ε),
      (K).isofibrations d ∧ IsRepresentableEquivalence d,
      ∀ z : point ⟶ A, IsRepresentableEquivalence (pt.from (mappingSpace K pt b z)),
      (monomorphisms SSet.{u}).rlp (joinExtensionsProjection a),
      ∀ n (f : (∂Δ[n + 1] : SSet.{u}) ⟶ A.obj),
        f.app _ (boundaryFirstVertex n) = t →
        ∃ g : Δ[n + 1] ⟶ A.obj, ∂Δ[n + 1].ι ≫ g = f] := by
  let : A.obj.Quasicategory := A.property
  tfae_have 1 → 2 := component A t
  tfae_have 2 → 1 := by
    rintro ⟨ε, h⟩
    obtain ⟨adj, _⟩ := initialAdjunctionOfComponent K pt v ε
    exact ⟨adj⟩
  tfae_have 1 ↔ 3 := CommaPointCriterion.initial_iff K pt b
  tfae_have 3 → 4 := by
    rintro ⟨hp, he⟩ z
    rw [pt.hom_ext (pt.from _) (commaP1 K b z)]
    exact ((K).trivialFibration_of_isPullback (FamilyCones.from_universal K b z).1 hp he).2
  tfae_have 4 → 6 := by
    intro h
    apply isInitial_iff_boundary.mp
    apply (isInitial_iff_rlp_monomorphisms_rightMappingSpace t).mpr
    exact fun z ↦ (right A t z).mpr (TerminalCriteria.weak A z t (h (pick A z)))
  tfae_have 6 → 5 := fun h ↦ under A t (isInitial_iff_boundary.mpr h)
  tfae_have 5 → 3 := by
    intro h
    refine ⟨CommaRightSection.isofibration_p₁ K b (𝟙 A), ?_⟩
    obtain ⟨f, hf, e⟩ := comparison A t
    apply (QCat.categoricalEquivalences_iff_representable d).mp
    apply (categoricalEquivalences.precomp_iff f (d).hom hf).mp
    rw [e]
    exact categoricalEquivalence_of_rlp_monomorphisms h
  tfae_finish

/-- The left adjunction and Joyal's initial vertex pick out exactly the same points. -/
theorem initial_iff :
    IsInitialElement pt v ↔ Quasicategories.IsInitial A.obj t :=
  ((tfae A t).out 1 6).trans isInitial_iff_boundary.symm

end LeanFormalizations.InfinityCosmos.InitialCriteria
