module

public import LeanFormalizations.InfinityCosmos.CosmologicalAdjunctionCreation

import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Right-inverse adjunctions along cosmological biequivalences

Riehl–Verity, *Elements of ∞-Category Theory*, Definition B.4.1 and its
co-dual, and Proposition 10.3.6(iii). A right adjoint right inverse has
invertible counit. A left adjoint right inverse has invertible unit.
Both conditions concern the original 1-cell. Strict rectification for
isofibrations in B.4.5 is a separate assertion.

The proofs use Mathlib's strict adjunction comparisons in
[`Bicategory/Adjunction/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L386-L401)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno)
and reflection of isomorphisms in
[`Functor/ReflectsIso/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L43-L53)
by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory
open scoped Simplicial

universe u v w

namespace LeanFormalizations

noncomputable section

namespace InfinityCosmos.HomotopyTwoCategory

variable {K : Type u} [Bicategory.{w, v} K] {A B : K}

/-- Elements B.4.1. The projection is the left adjoint, with invertible counit. -/
def HasRightAdjointRightInverse (p : A ⟶ B) : Prop :=
  ∃ r : B ⟶ A, ∃ adj : Bicategory.Adjunction p r, IsIso adj.counit

/-- The co-dual of Elements B.4.1. The projection is the right adjoint,
with invertible unit. -/
def HasLeftAdjointRightInverse (p : A ⟶ B) : Prop :=
  ∃ l : B ⟶ A, ∃ adj : Bicategory.Adjunction l p, IsIso adj.unit

end InfinityCosmos.HomotopyTwoCategory

open InfinityCosmos InfinityCosmos.HomotopyTwoCategory

namespace CosmologicalFunctor.IsBiequivalence

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  {K : InfinityCosmos C} {L : InfinityCosmos D} {F : CosmologicalFunctor K L}
  (hF : F.IsBiequivalence) {A B : HomotopyTwoCategory C} {p : A ⟶ B}
  {q : B ⟶ A} {q' : F.homotopyTwoFunctor.obj B ⟶ F.homotopyTwoFunctor.obj A}

include hF in
/-- The actual local functors preserve and reflect invertible 2-cells. -/
theorem isIso_map₂_iff {f g : A ⟶ B} (α : f ⟶ g) :
    IsIso (F.homotopyTwoFunctor.map₂ α) ↔ IsIso α := by
  let := hF.toHomotopyTwoCategory.localEquivalence A B
  exact isIso_iff_of_reflects_iso α (F.homotopyTwoFunctor.mapFunctor A B)

include hF in
/-- The strict comparison maps preserve and reflect invertibility of the counit. -/
theorem isIso_mapAdjunction_counit_iff (adj : Bicategory.Adjunction p q) :
    IsIso (F.homotopyTwoFunctor.mapAdjunction adj).counit ↔ IsIso adj.counit := by
  rw [StrictPseudofunctor.mapAdjunction_counit', isIso_comp_left_iff,
    isIso_comp_right_iff, hF.isIso_map₂_iff]

include hF in
/-- The strict comparison maps preserve and reflect invertibility of the unit. -/
theorem isIso_mapAdjunction_unit_iff (adj : Bicategory.Adjunction q p) :
    IsIso (F.homotopyTwoFunctor.mapAdjunction adj).unit ↔ IsIso adj.unit := by
  rw [StrictPseudofunctor.mapAdjunction_unit', isIso_comp_left_iff,
    isIso_comp_right_iff, hF.isIso_map₂_iff]

/-- In the actual right-adjoint lift, the mapped counit differs from
the prescribed counit by the whiskered comparison isomorphism. -/
theorem isIso_createRightAdjoint_counit_iff
    (adj : Bicategory.Adjunction (F.homotopyTwoFunctor.map p) q') :
    IsIso (hF.createRightAdjoint adj).adjunction.counit ↔ IsIso adj.counit := by
  rw [← hF.isIso_mapAdjunction_counit_iff, StrictPseudofunctor.mapAdjunction_counit',
    (hF.createRightAdjoint adj).map_counit, isIso_comp_left_iff]

/-- In the actual left-adjoint lift, the mapped unit differs from
the prescribed unit by the whiskered inverse comparison. -/
theorem isIso_createLeftAdjoint_unit_iff
    (adj : Bicategory.Adjunction q' (F.homotopyTwoFunctor.map p)) :
    IsIso (hF.createLeftAdjoint adj).adjunction.unit ↔ IsIso adj.unit := by
  rw [← hF.isIso_mapAdjunction_unit_iff, StrictPseudofunctor.mapAdjunction_unit',
    (hF.createLeftAdjoint adj).map_unit, isIso_comp_right_iff]

/-- Create a right adjoint right inverse, retaining its image isomorphism,
the two comparison equations and the invertibility of the source counit. -/
def createRightAdjointRightInverse
    (adj : Bicategory.Adjunction (F.homotopyTwoFunctor.map p) q') (h : IsIso adj.counit) :
    {r : F.RightAdjointLift adj // IsIso r.adjunction.counit} :=
  ⟨hF.createRightAdjoint adj, (hF.isIso_createRightAdjoint_counit_iff adj).2 h⟩

/-- Create a left adjoint right inverse, retaining its image isomorphism,
the two comparison equations and the invertibility of the source unit. -/
def createLeftAdjointRightInverse
    (adj : Bicategory.Adjunction q' (F.homotopyTwoFunctor.map p)) (h : IsIso adj.unit) :
    {l : F.LeftAdjointLift adj // IsIso l.adjunction.unit} :=
  ⟨hF.createLeftAdjoint adj, (hF.isIso_createLeftAdjoint_unit_iff adj).2 h⟩

include hF in
/-- Preservation and reflection of right adjoint right inverses for a fixed 1-cell. -/
theorem hasRightAdjointRightInverse_iff (p : A ⟶ B) :
    HasRightAdjointRightInverse p ↔ HasRightAdjointRightInverse (F.homotopyTwoFunctor.map p) := by
  constructor
  · rintro ⟨r, adj, h⟩
    exact ⟨F.homotopyTwoFunctor.map r, F.homotopyTwoFunctor.mapAdjunction adj,
      (hF.isIso_mapAdjunction_counit_iff adj).2 h⟩
  · rintro ⟨r, adj, h⟩
    let s := hF.createRightAdjointRightInverse adj h
    exact ⟨s.val.right, s.val.adjunction, s.property⟩

include hF in
/-- Preservation and reflection of left adjoint right inverses for a fixed 1-cell. -/
theorem hasLeftAdjointRightInverse_iff (p : A ⟶ B) :
    HasLeftAdjointRightInverse p ↔ HasLeftAdjointRightInverse (F.homotopyTwoFunctor.map p) := by
  constructor
  · rintro ⟨l, adj, h⟩
    exact ⟨F.homotopyTwoFunctor.map l, F.homotopyTwoFunctor.mapAdjunction adj,
      (hF.isIso_mapAdjunction_unit_iff adj).2 h⟩
  · rintro ⟨l, adj, h⟩
    let s := hF.createLeftAdjointRightInverse adj h
    exact ⟨s.val.left, s.val.adjunction, s.property⟩

end CosmologicalFunctor.IsBiequivalence

namespace CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- The zero row preserves and reflects right adjoint right inverses. -/
theorem rowZero_hasRightAdjointRightInverse_iff {X Y : CompleteSegalSpace.{u}}
    (p : X ⟶ Y) :
    HasRightAdjointRightInverse (ofHom p) ↔
      HasRightAdjointRightInverse (ofHom (rowZeroOnCompleteSegalSpaces.map p)) := by
  have h := rowZeroCosmologicalFunctor_isBiequivalence.hasRightAdjointRightInverse_iff
    (ofHom p)
  change _ ↔ HasRightAdjointRightInverse
    (ofHom ((underlyingFunctor rowZeroNativeEnrichedFunctor).map p)) at h
  rwa [rowZeroEnrichedUnderlying_map] at h

/-- The zero row preserves and reflects left adjoint right inverses. -/
theorem rowZero_hasLeftAdjointRightInverse_iff {X Y : CompleteSegalSpace.{u}}
    (p : X ⟶ Y) :
    HasLeftAdjointRightInverse (ofHom p) ↔
      HasLeftAdjointRightInverse (ofHom (rowZeroOnCompleteSegalSpaces.map p)) := by
  have h := rowZeroCosmologicalFunctor_isBiequivalence.hasLeftAdjointRightInverse_iff
    (ofHom p)
  change _ ↔ HasLeftAdjointRightInverse
    (ofHom ((underlyingFunctor rowZeroNativeEnrichedFunctor).map p)) at h
  rwa [rowZeroEnrichedUnderlying_map] at h

/-- The coherent nerve preserves and reflects right adjoint right inverses. -/
theorem coherentNerve_hasRightAdjointRightInverse_iff {X Y : SSet.QCat.{u}}
    (p : X ⟶ Y) :
    HasRightAdjointRightInverse (ofHom p) ↔
      HasRightAdjointRightInverse (ofHom (coherentNerveOnQCat.map p)) := by
  have h := coherentNerveCosmologicalFunctor_isBiequivalence.hasRightAdjointRightInverse_iff
    (ofHom p)
  change _ ↔ HasRightAdjointRightInverse
    (ofHom ((underlyingFunctor coherentNerveNativeEnrichedFunctor).map p)) at h
  rwa [coherentNerveEnrichedUnderlying_map] at h

/-- The coherent nerve preserves and reflects left adjoint right inverses. -/
theorem coherentNerve_hasLeftAdjointRightInverse_iff {X Y : SSet.QCat.{u}}
    (p : X ⟶ Y) :
    HasLeftAdjointRightInverse (ofHom p) ↔
      HasLeftAdjointRightInverse (ofHom (coherentNerveOnQCat.map p)) := by
  have h := coherentNerveCosmologicalFunctor_isBiequivalence.hasLeftAdjointRightInverse_iff
    (ofHom p)
  change _ ↔ HasLeftAdjointRightInverse
    (ofHom ((underlyingFunctor coherentNerveNativeEnrichedFunctor).map p)) at h
  rwa [coherentNerveEnrichedUnderlying_map] at h

-- The projection of the walking isomorphism to the point has both kinds
-- of right inverse. Transport each one through the two native functors
-- and reflect both back to the projection, which is not an isomorphism.
open SSet Limits in
example :
    let X : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let Y : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let p : X ⟶ Y := ObjectProperty.homMk (terminal.from coherentIso)
    let q := coherentNerveOnQCat.map p
    let t := rowZeroOnCompleteSegalSpaces.map q
    ¬ IsIso p ∧ HasRightAdjointRightInverse (ofHom t) ∧ HasLeftAdjointRightInverse (ofHom t) ∧
      HasRightAdjointRightInverse (ofHom p) ∧ HasLeftAdjointRightInverse (ofHom p) := by
  intro X Y p q t
  have hp : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hp
  let d := Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  have nr := coherentNerve_hasRightAdjointRightInverse_iff p
  have nl := coherentNerve_hasLeftAdjointRightInverse_iff p
  have zr := rowZero_hasRightAdjointRightInverse_iff q
  have zl := rowZero_hasLeftAdjointRightInverse_iff q
  have hr := zr.1 (nr.1 ⟨e.inv, e.adj, e.counit.isIso_hom⟩)
  have hl := zl.1 (nl.1 ⟨d.hom, d.adj, d.unit.isIso_hom⟩)
  refine ⟨?_, hr, hl, nr.2 (zr.2 hr), nl.2 (zl.2 hl)⟩
  intro h
  let i := (ObjectProperty.ι Quasicategory).map p
  have he : SSet.yonedaEquiv.symm coherentIso.x₀.{0} = SSet.yonedaEquiv.symm coherentIso.x₁ :=
    (cancel_mono i).1 (terminal.hom_ext _ _)
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) (SSet.yonedaEquiv.symm.injective he))

end CompleteSegalSpaces

end

end LeanFormalizations
