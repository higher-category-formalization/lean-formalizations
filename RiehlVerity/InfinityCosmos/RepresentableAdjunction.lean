module

public import LeanFormalizations.InfinityCosmos.CosmologicalHomotopyTwoFunctor
public import LeanFormalizations.InfinityCosmos.QuasicategoryEnrichedLimits
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Postcomposition adjunctions of functor quasicategories

Riehl–Verity, *Elements*, [Proposition 2.1.7(i)][rv]. The enriched
representable lands in the native simplicial category of quasicategories.
Uncurrying its composition law recovers associativity in the original
enrichment. The resulting strict 2-functor sends both the unit and the
counit to the corresponding cells of the postcomposition adjunction.

[rv]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=55

Uses Mathlib's [enriched associativity][assoc] by Kim Morrison,
[closed composition][closed] by Kim Morrison, Bhavik Mehta, Daniel Carranza
and Joël Riou, [enriched corepresentables][rep] by Joël Riou and
[mapping of adjunctions][adj] by Yuma Mizuno and Fernando Chu,
under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

[assoc]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L96-L99
[closed]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L383-L405
[rep]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L213
[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L384-L401
-/

@[expose] public section

open CategoryTheory Enriched MonoidalCategory MonoidalClosed SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (X : C)
  {A B : C}

/-- The quasicategory of functors out of the probe X. -/
def functorQCat (A : C) : SSet.QCat.{v} := ⟨sHom X A, K.functorSpaceQuasicategory X A⟩

set_option backward.isDefEq.respectTransparency false in
/-- Composition curried in the probe variable, with the native enrichment at the target. -/
def enrichedRepresentable : EnrichedFunctor SSet.{v} C SSet.QCat.{v} where
  obj := functorQCat K X
  map A B := curry (sHomComp X A B)
  map_id A := by
    change eId SSet.{v} A ≫ curry (eComp SSet.{v} X A A) = curry (ρ_ (sHom X A)).hom
    rw [← curry_natural_left]
    congr 1
    apply (cancel_epi (ρ_ (sHom X A)).inv).mp
    rw [e_comp_id, Iso.inv_hom_id]
  map_comp A B D := by
    change eComp SSet.{v} A B D ≫ curry (eComp SSet.{v} X A D) =
      (curry (eComp SSet.{v} X A B) ⊗ₘ curry (eComp SSet.{v} X B D)) ≫
        eComp SSet.{v} (sHom X A) (sHom X B) (sHom X D)
    rw [SSet.eComp_eq_monoidalClosed_comp, MonoidalClosed.comp_eq]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
      compTranspose_eq, tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [← uncurry_eq, uncurry_curry,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
    rw [← uncurry_eq, uncurry_curry, e_assoc]

/-- The morphisms are the original simplicial postcomposition maps. -/
def postcomposeQCat (f : A ⟶ B) : functorQCat K X A ⟶ functorQCat K X B :=
  ObjectProperty.homMk ((eCoyoneda SSet.{v} X).map f)

set_option backward.isDefEq.respectTransparency false in
/-- On 1-cells the enriched construction acts by postcomposition. -/
theorem enrichedRepresentable_map (f : A ⟶ B) :
    (underlyingFunctor (enrichedRepresentable K X)).map f = postcomposeQCat K X f := by
  change (eHomEquiv SSet.{v}).symm (eHomEquiv SSet.{v} f ≫ (enrichedRepresentable K X).map A B) = _
  apply (Equiv.symm_apply_eq _).2
  change eHomEquiv SSet.{v} f ≫ curry (sHomComp X A B) = curry' (eHomWhiskerLeft SSet.{v} X f)
  rw [← curry_natural_left, curry', eHomWhiskerLeft, Iso.hom_inv_id_assoc]

/-- Postcomposition preserves the given adjunction for every probe. -/
def representableAdjunction {f : A ⟶ B} {g : B ⟶ A}
    (L : Bicategory.Adjunction (ofHom f) (ofHom g)) :
    Bicategory.Adjunction (ofHom (postcomposeQCat K X f)) (ofHom (postcomposeQCat K X g)) := by
  rw [← enrichedRepresentable_map, ← enrichedRepresentable_map]
  exact (mapEnriched (enrichedRepresentable K X)).mapAdjunction L

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
