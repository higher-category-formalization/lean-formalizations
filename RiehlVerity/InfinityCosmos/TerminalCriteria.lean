module

public import RiehlVerity.InfinityCosmos.TerminalSlice
public import RiehlVerity.InfinityCosmos.TerminalMappingSpace
public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all RiehlVerity.InfinityCosmos.TerminalSlice
import all RiehlVerity.InfinityCosmos.BasedElements
import Mathlib.Tactic.TFAE

/-!
# Six criteria for a terminal element

[Riehl–Verity, *Elements*, Proposition F.1.1, pp.551–552](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=565).

Use the native point and the actual internal comma objects. Compare
the underlying mapping space to the cylinder fiber by the created
pullback of the two evaluations, reversing both products to put the
source first. A representable equivalence to the point then gives weak
contractibility of the cylinder. Apply Cisinski 4.3.11 to obtain the
boundary criterion. The unit test specializes the terminal half of
`BasedElements.zero_iff` without requiring initiality.

Mathlib [adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno),
[limit comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/IsLimit.lean#L154-L162)
by Reid Barton, Mario Carneiro, Kim Morrison and Floris van Doorn (copyright 2018 Kim Morrison),
[binary fans](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryFan.lean#L257-L264)
by Kim Morrison and Bhavik Mehta (copyright 2019 Kim Morrison),
[cartesian products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L101)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier (copyright 2019 Kim Morrison and Adam Topaz),
[pullback transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L80-L102)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison) and
[equivalent conditions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/List/TFAE.lean#L54-L62)
by Johan Commelin and Simon Hudon (copyright 2018 Johan Commelin).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits Bicategory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial
universe u

namespace LeanFormalizations.InfinityCosmos.TerminalCriteria
open Quasicategories HomotopyTwoCategory TerminalSlice MorphismProperty

local notation "K" => quasicategoryInfinityCosmos
variable (A : QCat.{u}) (t x : A.obj _⦋0⦌)
local notation "a" => pick A x
local notation "b" => pick A t
local notation "M" => mappingSpace K pt a b

local notation "F" => (ObjectProperty.ι Quasicategory)
local notation "T" => (quasicategoryInfinityCosmos.cotensor Δ[1] A)
local notation "p" => (SSet.const (Y := A.obj ⊗ A.obj) (x, t) : Δ[0] ⟶ A.obj ⊗ A.obj)
local notation "w" => commaToInterval K a b

private theorem pair [HasBinaryProduct A A] :
    ∃ e : (A ⨯ A).obj ≅ A.obj ⊗ A.obj,
      e.hom ≫ CartesianMonoidalCategory.fst _ _ = (F).map (prod.snd : A ⨯ A ⟶ A) ∧
      e.hom ≫ CartesianMonoidalCategory.snd _ _ = (F).map (prod.fst : A ⨯ A ⟶ A) := by
  let h := BinaryFan.isLimitMapConeEquiv (isLimitOfPreserves F (prodIsProd A A))
  let g := CartesianMonoidalCategory.tensorProductIsBinaryProduct A.obj A.obj
  let e : (A ⨯ A).obj ≅ A.obj ⊗ A.obj := h.conePointUniqueUpToIso g
  refine ⟨e ≪≫ β_ A.obj A.obj, ?_, ?_⟩
  · simp only [Iso.trans_hom, Category.assoc, CartesianMonoidalCategory.braiding_hom_fst]
    exact h.conePointUniqueUpToIso_hom_comp g ⟨WalkingPair.right⟩
  · simp only [Iso.trans_hom, Category.assoc, CartesianMonoidalCategory.braiding_hom_snd]
    exact h.conePointUniqueUpToIso_hom_comp g ⟨WalkingPair.left⟩

/-- The chosen mapping space in the quasicategory cosmos has the literal
fixed-endpoint cylinder as its underlying simplicial set up to isomorphism. -/
theorem fiber :
    ∃ e : (M).obj ≅ cylinderMappingFiber x t,
      e.hom ≫ pullback.fst (arrowEndpoints A.obj) p = (w).hom := by
  let : HasBinaryProducts QCat.{u} := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨e, h₀, h₁⟩ := pair A
  let r := prod.lift ((T).intervalEndpoint 1) ((T).intervalEndpoint 0)
  let s := prod.lift b a
  let : CreatesLimit (cospan r s) F :=
    QCat.createsPullbackOfIsofibration _ _ (isofibration_intervalEndpointPair_of_cosmos K A)
  let : HasLimit (cospan r s ⋙ F) := hasLimit_of_iso (cospanCompIso F _ _).symm
  have h : IsPullback ((F).map w) ((F).map (pt.from M)) ((F).map r) ((F).map s) :=
    (F).map_isPullback (mappingSpace_isPullback K pt a b).flip
  have sq : IsPullback (w).hom (pt.from M).hom (arrowEndpoints A.obj) p := by
    refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
      (by simp) (by simp) ?_ ?_
    · erw [Iso.refl_hom, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · erw [Category.assoc, h₀, ← Functor.map_comp, prod.lift_snd, arrowEndpoints,
          CartesianMonoidalCategory.lift_fst]
        exact TerminalSlice.endpoint A 0
      · erw [Category.assoc, h₁, ← Functor.map_comp, prod.lift_fst, arrowEndpoints,
          CartesianMonoidalCategory.lift_snd]
        exact TerminalSlice.endpoint A 1
    · erw [Iso.refl_hom, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · erw [Category.assoc, h₀, ← Functor.map_comp, prod.lift_snd]
        rfl
      · erw [Category.assoc, h₁, ← Functor.map_comp, prod.lift_fst]
        rfl
  exact ⟨sq.isoPullback, sq.isoPullback_hom_fst⟩

private theorem weak (h : IsRepresentableEquivalence (pt.from M)) :
    IsWeaklyContractible (cylinderMappingFiber x t) := by
  obtain ⟨e, _⟩ := fiber A t x
  let j := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
  have q : categoricalEquivalences (pt.from M).hom :=
    (QCat.categoricalEquivalences_iff_representable (pt.from M)).mpr h
  have f : terminal.from (cylinderMappingFiber x t) =
      e.inv ≫ (pt.from M).hom ≫ j.hom := terminal.hom_ext _ _
  apply isIso_toKanHomotopyCategory_map_of_categoricalEquivalences (f := terminal.from _)
  rw [f]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.inv)
    (categoricalEquivalences.comp_mem _ _ q (categoricalEquivalences.of_isIso j.hom))

local notation "u₀" => ofHom (pt.from A)
local notation "v" => ofHom b

/-- The component at t alone suffices, retaining the given transformation as unit. -/
theorem withUnit (η : 𝟙 (of A) ⟶ u₀ ≫ v) (h : IsIso (v ◁ η)) :
    ∃ adj : Bicategory.Adjunction u₀ v, adj.unit = η :=
  BasedElements.terminalOfUnit K pt v η

private theorem component (h : IsTerminalElement pt v) :
    ∃ η : 𝟙 (of A) ⟶ u₀ ≫ v, IsIso (v ◁ η) := by
  have e : v ≫ u₀ ≫ v = ofHom (pt.from point) ≫ v := by
    rw [← Strict.assoc, show v ≫ u₀ = ofHom (pt.from point) from pt.hom_ext _ _]
  have f : v ≫ 𝟙 (of A) = v ≫ u₀ ≫ v := by
    rw [e, show ofHom (pt.from point) = 𝟙 (of point) from pt.hom_ext _ _,
      Strict.id_comp, Strict.comp_id]
  exact ⟨h.some.unit, BasedElements.isoOfUnique _ f (BasedElements.toTerminal K pt v h _ _ e)⟩

/-- The six terminal element conditions of Elements Proposition F.1.1,
in order, for one fixed point in an arbitrary quasicategory. -/
theorem tfae :
    List.TFAE [
      Nonempty (Bicategory.Adjunction u₀ v),
      ∃ η : 𝟙 (of A) ⟶ u₀ ≫ v, IsIso (v ◁ η),
      (K).isofibrations (commaP0 K (𝟙 A) b) ∧ IsRepresentableEquivalence (commaP0 K (𝟙 A) b),
      ∀ z : point ⟶ A, IsRepresentableEquivalence (pt.from (mappingSpace K pt z b)),
      (monomorphisms SSet.{u}).rlp (leftJoinExtensionsProjection (b).hom),
      ∀ n (f : (∂Δ[n + 1] : SSet.{u}) ⟶ A.obj),
        f.app _ (boundaryLastVertex n) = t →
        ∃ g : Δ[n + 1] ⟶ A.obj, ∂Δ[n + 1].ι ≫ g = f] := by
  let : A.obj.Quasicategory := A.property
  tfae_have 1 → 2 := component A t
  tfae_have 2 → 1 := by
    rintro ⟨η, h⟩
    obtain ⟨adj, _⟩ := withUnit A t η h
    exact ⟨adj⟩
  tfae_have 1 ↔ 3 := CommaPointCriterion.terminal_iff K pt b
  tfae_have 1 → 4 := fun h z ↦ (TerminalMappingSpace.contractible K pt z b h).2
  tfae_have 4 → 6 := by
    intro h
    apply ((finalObjectCriteria_tfae t).out 2 6).mp
    exact fun z ↦ weak A t z (h (pick A z))
  tfae_have 1 ↔ 5 := TerminalSlice.terminal_iff A t
  tfae_have 1 ↔ 6 := TerminalSlice.terminal_iff_final A t
  tfae_finish

end LeanFormalizations.InfinityCosmos.TerminalCriteria
