module

public import RiehlVerity.InfinityCosmos.CosmologicalHomotopyTwoFunctor
public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryEquivalence

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The 2-functor induced by a cosmological functor

Apply the monoidal homotopy category functor to an enriched functor. The
action on 1-cells is the original underlying functor, and the local actions
are the induced functors on the homotopy categories of the simplicial homs.

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 10.3.1 states that
a cosmological biequivalence induces a biequivalence of homotopy 2-categories.

The endpoint transport in `mapHom_hComp` adapts Mathlib's
[`CatEnrichedOrdinary.hComp_assoc`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L302-L313)
by Mario Carneiro and Emily Riehl. Copyright (c) 2025 Mario Carneiro.
All rights reserved. The adapted portion is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are
licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched SimplicialCategory
open scoped Simplicial

universe v u w

namespace LeanFormalizations

open InfinityCosmos

noncomputable section

open InfinityCosmos.HomotopyTwoCategory

namespace CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- Zero row induces a biequivalence of homotopy 2-categories. -/
theorem rowZeroHomotopyTwoFunctor_isBiequivalence :
    HomotopyTwoCategory.IsBiequivalence rowZeroCosmologicalFunctor.{u}.homotopyTwoFunctor :=
  rowZeroCosmologicalFunctor_isBiequivalence.toHomotopyTwoCategory

/-- The coherent nerve induces a biequivalence of homotopy 2-categories. -/
theorem coherentNerveHomotopyTwoFunctor_isBiequivalence :
    HomotopyTwoCategory.IsBiequivalence coherentNerveCosmologicalFunctor.{u}.homotopyTwoFunctor :=
  coherentNerveCosmologicalFunctor_isBiequivalence.toHomotopyTwoCategory

-- The walking arrow gives a 2-cell between distinct maps from the point.
-- Under the coherent nerve the image is represented by the image edge
-- with the prescribed endpoints, and it has no inverse.
open MonoidalCategory in
example :
    let A : SSet.QCat.{0} := ⟨𝟙_ SSet, (SSet.quasicategory_iff_of_isTerminal (𝟙 _)
      CartesianMonoidalCategory.isTerminalTensorUnit).2 ⟨SSet.innerFibrations.of_isIso _⟩⟩
    let B : SSet.QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
    let N := coherentNerveCosmologicalFunctor.{0}
    ∃ f g : of A ⟶ of B, ∃ e : (sHom A B).Edge (homEquiv' A B f) (homEquiv' A B g),
      let α : f ⟶ g := twoCellEquiv.symm (SSet.HomotopyCategory.homMk e)
      f ≠ g ∧ ¬ IsIso α ∧ ¬ IsIso (N.homotopyTwoFunctor.map₂ α) ∧
        twoCellEquiv (X := N.enriched.obj A) (Y := N.enriched.obj B)
          (N.homotopyTwoFunctor.map₂ α) =
        eqToHom (homFunctor_obj_map N.enriched f) ≫
          SSet.HomotopyCategory.homMk (e.map (N.enriched.map A B)) ≫
            eqToHom (homFunctor_obj_map N.enriched g).symm := by
  intro A B N
  let i : nerve (Fin 2) ≅ sHom A B :=
    (MonoidalClosed.unitNatIso (C := SSet)).app (nerve (Fin 2))
  let x : nerve (Fin 2) _⦋0⦌ := nerveEquiv.symm 0
  let y : nerve (Fin 2) _⦋0⦌ := nerveEquiv.symm 1
  let f := ofHom ((homEquiv' A B).symm (i.hom.app _ x))
  let g := ofHom ((homEquiv' A B).symm (i.hom.app _ y))
  have hx : homEquiv' A B f = i.hom.app _ x := (homEquiv' A B).apply_symm_apply _
  have hy : homEquiv' A B g = i.hom.app _ y := (homEquiv' A B).apply_symm_apply _
  let d : (nerve (Fin 2)).Edge x y := nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  let e := (d.map i.hom).ofEq hx.symm hy.symm
  let α : f ⟶ g := twoCellEquiv.symm (SSet.HomotopyCategory.homMk e)
  have noBack (β : g ⟶ f) : False := by
    let := quasicategoryInfinityCosmos.functorSpaceQuasicategory A B
    obtain ⟨b, _⟩ := exists_edge β
    have hi (z : nerve (Fin 2) _⦋0⦌) : i.inv.app _ (i.hom.app _ z) = z := by
      rw [← NatTrans.comp_app_apply, i.hom_inv_id]
      rfl
    let r := ((b.ofEq hy hx).map i.inv).ofEq (hi y) (hi x)
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv r))
  refine ⟨f, g, e, fun h ↦ noBack (eqToHom h.symm), fun h ↦ noBack (inv α), ?_, rfl⟩
  intro h
  let G := N.homotopyTwoFunctor.mapFunctor (of A) (of B)
  let : G.IsEquivalence := coherentNerveHomotopyTwoFunctor_isBiequivalence.localEquivalence _ _
  let : IsIso (G.map α) := h
  let := isIso_of_reflects_iso α G
  exact noBack (inv α)

end CompleteSegalSpaces

end

end LeanFormalizations
