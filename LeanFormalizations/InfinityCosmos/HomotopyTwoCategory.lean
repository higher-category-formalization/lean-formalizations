module

public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.Bicategory.CatEnriched

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# The homotopy 2-category of a simplicial category

Changing enrichment along the cartesian monoidal homotopy category functor gives the
strict 2-category of Riehl–Verity, *Elements of ∞-Category Theory* (2022), Definition
1.4.1 and Digression 1.4.2. Its underlying ordinary category is the original category.
When a simplicial hom is a quasicategory, each 2-cell in that hom is represented by
a single edge, as in the first assertion of Lemma 1.4.3(i).

The change-of-enrichment proof generalizes Emily Riehl's Mathlib construction for
quasicategories (Apache-2.0).
[`SSet.QCat.catEnrichedOrdinaryCategory`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/StrictBicategory.lean#L53-L58)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- The ordinary enrichment obtained by applying the homotopy category functor to each
simplicial hom. -/
instance homotopyEnrichment :
    EnrichedOrdinaryCategory Cat (TransportEnrichment SSet.hoFunctor.{v} C) :=
  TransportEnrichment.enrichedOrdinaryCategory C SSet.hoFunctor
    (fun X ↦ (SSet.hoFunctor.unitHomEquiv X).trans (Functor.equivCatHom _ _))
    (fun X x ↦ congrArg Functor.toCatHom (SSet.hoFunctor.unitHomEquiv_eq X x))

/-- The strict bicategory obtained by applying the homotopy category functor to each
simplicial hom. Its objects and 1-cells are those of `C`. -/
abbrev HomotopyTwoCategory (C : Type u) [Category.{v} C] :=
  CatEnrichedOrdinary (TransportEnrichment SSet.hoFunctor.{v} C)

namespace HomotopyTwoCategory

variable {C}

/-- An object of the original category, regarded as an object of the homotopy 2-category. -/
abbrev of (X : C) : HomotopyTwoCategory C := X

/-- A 2-cell is a morphism in the homotopy category of the simplicial hom between
the vertices corresponding to its endpoints. -/
def twoCellEquiv {X Y : C} {f g : of X ⟶ of Y} :
    (f ⟶ g) ≃
      (SSet.HomotopyCategory.mk (homEquiv' X Y f) ⟶
        SSet.HomotopyCategory.mk (homEquiv' X Y g)) where
  toFun α := CatEnrichedOrdinary.Hom.base α
  invFun α := CatEnrichedOrdinary.Hom.mk α
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each 2-cell in a quasicategorical simplicial hom is represented by an edge
with the specified endpoints. -/
theorem exists_edge {X Y : C} [SSet.Quasicategory (sHom X Y)] {f g : of X ⟶ of Y}
    (α : f ⟶ g) :
    ∃ e : (sHom X Y).Edge (homEquiv' X Y f) (homEquiv' X Y g),
      SSet.HomotopyCategory.homMk e = twoCellEquiv α := by
  let Z := sHom X Y
  have represents (x y : Z.HomotopyCategory) (a : x ⟶ y) :
      ∃ e : Z.Edge (SSet.HomotopyCategory.objEquiv x) (SSet.HomotopyCategory.objEquiv y),
        SSet.HomotopyCategory.homMk e = a := by
    induction a using SSet.HomotopyCategory.hom_rec with
    | homMk e => exact ⟨e, rfl⟩
    | comp a b ha hb =>
      obtain ⟨e, rfl⟩ := ha
      obtain ⟨d, rfl⟩ := hb
      let : SSet.Quasicategory Z := inferInstanceAs (SSet.Quasicategory (sHom X Y))
      obtain ⟨⟨k, hk⟩⟩ := SSet.Truncated.Quasicategory₂.fill21 e.toTruncated d.toTruncated
      exact ⟨SSet.Edge.ofTruncated k, (SSet.HomotopyCategory.homMk_comp_homMk
        (SSet.Edge.CompStruct.ofTruncated hk)).symm⟩
  exact represents _ _ (twoCellEquiv α)

end HomotopyTwoCategory

/-- The hom from the point to the nerve of the walking arrow has a 2-cell between
distinct 1-cells, witnessed by the edge from `0` to `1`. -/
example : ∃ f g : HomotopyTwoCategory.of (𝟙_ SSet.{0}) ⟶
      HomotopyTwoCategory.of (nerve (Fin 2)), f ≠ g ∧ Nonempty (f ⟶ g) := by
  let B := nerve (Fin 2)
  let i : B ≅ sHom (𝟙_ SSet) B := (MonoidalClosed.unitNatIso (C := SSet)).app B
  let x : B _⦋0⦌ := nerveEquiv.symm 0
  let y : B _⦋0⦌ := nerveEquiv.symm 1
  let e : B.Edge x y := nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  let f := (homEquiv' (𝟙_ SSet) B).symm (i.hom.app (op ⦋0⦌) x)
  let g := (homEquiv' (𝟙_ SSet) B).symm (i.hom.app (op ⦋0⦌) y)
  refine ⟨f, g, ?_, ⟨HomotopyTwoCategory.twoCellEquiv.symm ?_⟩⟩
  · intro h
    have hxy : i.hom.app (op ⦋0⦌) x = i.hom.app (op ⦋0⦌) y :=
      (homEquiv' (𝟙_ SSet) B).symm.injective h
    have hinj : Function.Injective (i.hom.app (op ⦋0⦌)) :=
      (mono_iff_injective _).mp inferInstance
    exact (by decide : (0 : Fin 2) ≠ 1) (nerveEquiv.symm.injective (hinj hxy))
  · change SSet.HomotopyCategory.mk (homEquiv' (𝟙_ SSet) B f) ⟶
      SSet.HomotopyCategory.mk (homEquiv' (𝟙_ SSet) B g)
    simpa only [f, g, Equiv.apply_symm_apply] using SSet.HomotopyCategory.homMk (e.map i.hom)

end

end LeanFormalizations.InfinityCosmos
