module

public import LeanFormalizations.InfinityCosmos.Basic
public import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
public import LeanFormalizations.Quasicategories.EnrichedOver
public import LeanFormalizations.Quasicategories.HomotopyPullbackComparison
public import Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Functor spaces over a fixed base

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 1.2.22(i)–(ii)
and the local comparison of Proposition 3.6.2. Restrict the simplicial
enrichment of the overcategory to the specified isofibrations. Its homs
are strict fibers of postcomposition, and the comparison from their
homotopy categories into the strict categorical pullbacks is smothering.
The other sliced-cosmos axioms and the comparison 2-functor are separate
constructions.

The restriction of enrichment follows Mathlib's
[full subcategory construction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L326-L347)
by Joël Riou (copyright (c) 2024 Joël Riou). We use the
[restricted overcategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Comma.lean#L605-L668)
by Christian Merten (copyright (c) 2024 Christian Merten), the
[hom equivalence for a fully faithful functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L143-L168)
by Kim Morrison (copyright (c) 2018 Kim Morrison), and the
[simplicial hom and vertex equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L46-L69)
by Joël Riou (copyright (c) 2024 Joël Riou). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SimplicialCategory
open CartesianMonoidalCategory (toUnit isTerminalTensorUnit)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open Quasicategories EnrichedOver

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The ordinary category of the chosen isofibrations over a fixed base,
with all strictly commuting triangles as morphisms. -/
def Slice (K : InfinityCosmos C) (B : C) := K.isofibrations.Over ⊤ B

namespace Slice

variable {K : InfinityCosmos C} {B : C}

instance category : Category (K.Slice B) :=
  inferInstanceAs (Category (K.isofibrations.Over ⊤ B))

/-- An isofibration viewed as a slice object. -/
def mk {E : C} (p : E ⟶ B) (hp : K.isofibrations p) : K.Slice B :=
  MorphismProperty.Over.mk ⊤ p hp

/-- The structure map of a slice object. -/
abbrev projection (p : K.Slice B) : p.left ⟶ B := p.hom

/-- A morphism in the slice is a strict triangle over the base. -/
def homMk {p q : K.Slice B} (f : p.left ⟶ q.left)
    (h : f ≫ q.projection = p.projection) : p ⟶ q :=
  MorphismProperty.Over.homMk f h

theorem triangle {p q : K.Slice B} (f : p ⟶ q) : f.left ≫ q.projection = p.projection :=
  MorphismProperty.Over.w f

/-- The inclusion of the full subcategory into the ordinary overcategory. -/
def toOver (K : InfinityCosmos C) (B : C) : K.Slice B ⥤ Over B :=
  MorphismProperty.Over.forget K.isofibrations ⊤ B

instance toOverFull : (toOver K B).Full :=
  inferInstanceAs (MorphismProperty.Over.forget K.isofibrations ⊤ B).Full

instance toOverFaithful : (toOver K B).Faithful :=
  inferInstanceAs (MorphismProperty.Over.forget K.isofibrations ⊤ B).Faithful

/-- Restrict the strict enriched overcategory to the chosen isofibrations. -/
instance simplicialCategory : SimplicialCategory (K.Slice B) :=
  let F := Fibers.ofHasPullbacks SSet.{v} B
  let U := toOver K B
  letI := F.enrichment
  { Hom := fun p q ↦ sHom (U.obj p) (U.obj q)
    id := fun p ↦ eId SSet (U.obj p)
    comp := fun p q r ↦ sHomComp (U.obj p) (U.obj q) (U.obj r)
    homEquiv := (Functor.FullyFaithful.ofFullyFaithful U).homEquiv.trans (eHomEquiv SSet)
    homEquiv_id := fun p ↦ by
      change eHomEquiv SSet (U.map (𝟙 p)) = eId SSet (U.obj p)
      rw [U.map_id, eHomEquiv_id]
    homEquiv_comp := fun f g ↦ by
      change eHomEquiv SSet (U.map (f ≫ g)) = _
      rw [U.map_comp, eHomEquiv_comp]
      rfl }

/-- The enriched forgetful functor sends a projection to its domain. -/
def forget (K : InfinityCosmos C) (B : C) : EnrichedFunctor SSet.{v} (K.Slice B) C :=
  let F := Fibers.ofHasPullbacks SSet.{v} B
  let U := toOver K B
  letI := F.enrichment
  { obj := fun p ↦ p.left
    map := fun p q ↦ F.ι (U.obj p) (U.obj q)
    map_id := fun p ↦ F.forget.map_id (U.obj p)
    map_comp := fun p q r ↦ F.comp_ι (U.obj p) (U.obj q) (U.obj r) }

variable (p q : K.Slice B)

/-- The forgetful map on each simplicial hom is the fiber inclusion. -/
theorem isPullback :
    IsPullback ((forget K B).map p q) (toUnit (sHom p q))
      ((eCoyoneda SSet.{v} p.left).map q.projection) (eHomEquiv SSet p.projection) :=
  (Fibers.ofHasPullbacks SSet.{v} B).isPullback ((toOver K B).obj p) ((toOver K B).obj q)

/-- The unit point of an ordinary triangle maps to the unit point
of its underlying morphism of domains. -/
theorem point_forget {p q : K.Slice B} (f : p ⟶ q) :
    eHomEquiv SSet f ≫ (forget K B).map p q = eHomEquiv SSet f.left :=
  (Fibers.ofHasPullbacks SSet.{v} B).point_ι ((toOver K B).map f)

/-- A unit point of the fiber determines the underlying map of the
corresponding strict triangle by the actual fiber inclusion. -/
theorem point_forget_symm (x : 𝟙_ SSet.{v} ⟶ sHom p q) :
    ((eHomEquiv SSet).symm x).left =
      (eHomEquiv SSet).symm (x ≫ (forget K B).map p q) := by
  apply (eHomEquiv SSet).injective
  erw [← point_forget, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The point equation evaluated at the vertex of the simplicial unit. -/
theorem forget_vertex {p q : K.Slice B} (f : p ⟶ q) :
    ((forget K B).map p q).app (op ⦋0⦌) (homEquiv' p q f) =
      homEquiv' p.left q.left f.left :=
  congrArg (sHom p.left q.left).unitHomEquiv (point_forget f)

private theorem unit_quasicategory : SSet.Quasicategory (𝟙_ SSet.{v}) :=
  (SSet.quasicategory_iff_of_isTerminal (𝟙 _) isTerminalTensorUnit).2
    ⟨SSet.innerFibrations.of_isIso _⟩

/-- The functor space over the base is a quasicategory. -/
theorem functorSpaceQuasicategory : SSet.Quasicategory (sHom p q) := by
  let : SSet.Quasicategory (𝟙_ SSet.{v}) := unit_quasicategory
  exact (SSet.quasicategory_and_isofibration_of_isPullback (isPullback p q)
    (K.representable_isofibration p.left q.prop)).1

/-- The local comparison into the strict pullback of homotopy categories.
We put the representable isofibration on the second leg. -/
def comparison :
    SSet.hoFunctor.obj (sHom p q) ⟶ Limits.pullback (SSet.hoFunctor.map (eHomEquiv SSet p.projection))
      (SSet.hoFunctor.map ((eCoyoneda SSet.{v} p.left).map q.projection)) :=
  HomotopyPullback.comparison (isPullback p q).flip

@[reassoc (attr := simp)]
theorem comparison_fst :
    comparison p q ≫ pullback.fst _ _ = SSet.hoFunctor.map (toUnit (sHom p q)) :=
  HomotopyPullback.comparison_fst (isPullback p q).flip

@[reassoc (attr := simp)]
theorem comparison_snd :
    comparison p q ≫ pullback.snd _ _ = SSet.hoFunctor.map ((forget K B).map p q) :=
  HomotopyPullback.comparison_snd (isPullback p q).flip

/-- The comparison is bijective on objects, full and conservative. -/
theorem comparison_isSmothering :
    Function.Bijective (comparison p q).toFunctor.obj ∧ IsSmothering (comparison p q).toFunctor := by
  let : SSet.Quasicategory (𝟙_ SSet.{v}) := unit_quasicategory
  let : SSet.Quasicategory ((eCoyoneda SSet.{v} p.left).obj B) :=
    K.functorSpaceQuasicategory p.left B
  exact HomotopyPullback.comparison_isSmothering (isPullback p q).flip
    (K.representable_isofibration p.left q.prop)

end Slice

end

end LeanFormalizations.InfinityCosmos
