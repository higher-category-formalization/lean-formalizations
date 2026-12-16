module

public import LeanFormalizations.Quasicategories.KappaRightExact
public import LeanFormalizations.Quasicategories.LimitCones
public import LeanFormalizations.Quasicategories.UndercategoryRelativeComparison

import LeanFormalizations.Quasicategories.KappaRightExactPointTest
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Right exactness from preservation of colimits

For [HTT Proposition 5.3.2.9(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411),
a diagram in the point-overcategory pullback gives a diagram in the source and a
cocone on its image. A comparison from the image of a colimit cocone to that
cocone gives the required extension after reassociating the join.
-/

@[expose] public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- Existence of colimits for diagrams indexed by arbitrary `κ`-small simplicial sets
in the ambient simplicial universe. -/
def HasKappaSmallColimits (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ ⦃K : SSet.{u}⦄, IsKappaSmall K κ → ∀ p : K ⟶ C, ∃ c, IsColimitCocone p c

/-- Postcomposition sends every colimit cocone on a `κ`-small simplicial diagram
to a colimit cocone on its image. -/
def PreservesKappaSmallColimits {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{v}) : Prop :=
  ∀ ⦃K : SSet.{u}⦄, IsKappaSmall K κ → ∀ ⦃p : K ⟶ C⦄ ⦃c : (joinExtensions p) _⦋0⦌⦄,
    IsColimitCocone p c → IsColimitCocone (p ≫ f) ((joinExtensionsPostcomp p f).app _ c)

/-- If the source has `κ`-small colimits and the functor preserves them, the functor
is `κ`-right exact (HTT Proposition 5.3.2.9(2)). -/
theorem isKappaRightExact_of_preservesKappaSmallColimits
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) {f : C ⟶ D}
    (hC : HasKappaSmallColimits C κ) (hf : PreservesKappaSmallColimits f κ) :
    IsKappaRightExact f κ := by
  apply isKappaRightExact_of_pointOvercategoryPullback hκ
  intro y
  let P : SSet.{u} := Δ[0]
  let yMap : P ⟶ D := SSet.const y
  let q := leftJoinExtensionsProjection yMap
  let : SSet.InnerFibration (pullback.fst f q) :=
    ⟨rightFibrations_le_innerFibrations _
      (rightFibrations.pullback_fst f q (rightFibrations_leftJoinExtensionsProjection yMap))⟩
  change IsKappaFiltered (pullback f q) κ
  refine ⟨SSet.quasicategory_of_innerFibration (pullback.fst f q), hκ, ?_⟩
  intro K hK d
  let p : K ⟶ C := d ≫ pullback.fst f q
  let dSlice : K ⟶ leftJoinExtensions yMap := d ≫ pullback.snd f q
  let adj := simplicialJoinUnderRightAdjunction P
  let a := (adj.homEquiv K (Under.mk yMap)).symm dSlice
  let b : simplicialJoin K P ⟶ D := a.right
  have hbLeft : simplicialJoinInl K P ≫ b = p ≫ f := by
    have h := simplicialJoinUnderRight_homEquiv_projection a
    change adj.homEquiv K (Under.mk yMap) a ≫ q = simplicialJoinInl K P ≫ b at h
    rw [show adj.homEquiv K (Under.mk yMap) a = dSlice from Equiv.apply_symm_apply _ _] at h
    exact h.symm.trans (by
      change (d ≫ pullback.snd f q) ≫ q = (d ≫ pullback.fst f q) ≫ f
      simp only [Category.assoc, pullback.condition (f := f) (g := q)])
  let targetCocone := (joinExtensionsSimplexEquiv (p ≫ f) ⦋0⦌).symm ⟨b, hbLeft⟩
  obtain ⟨c, hc⟩ := hC hK p
  let cMap : simplicialJoin K P ⟶ C := (joinExtensionsSimplexEquiv p ⦋0⦌ c).val
  have hcLeft : simplicialJoinInl K P ≫ cMap = p := (joinExtensionsSimplexEquiv p ⦋0⦌ c).property
  obtain ⟨edge, hSrc, hTgt⟩ := (hf hK hc).exists_comparison targetCocone
  let edgeMap : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ D :=
    (joinExtensionsSimplexEquiv (p ≫ f) ⦋1⦌ edge).val
  have edgeSrc : simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) ≫
      edgeMap = cMap ≫ f := by
    exact congrArg (fun s ↦ (joinExtensionsSimplexEquiv (p ≫ f) ⦋0⦌ s).val) hSrc
  have edgeTgt : simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
      edgeMap = b := by
    exact congrArg (fun s ↦ (joinExtensionsSimplexEquiv (p ≫ f) ⦋0⦌ s).val) hTgt
  let edgeIso := simplicialJoinStdIso.{u} 0 0
  let assoc := simplicialJoinAssociator K P P
  let i := simplicialJoinInl K P
  let j := simplicialJoinBifunctor.map (i ×ₘ 𝟙 P)
  let m : simplicialJoin (simplicialJoin K P) P ⟶ D :=
    assoc.hom ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ edgeIso.hom) ≫ edgeMap
  have hmLeft : simplicialJoinInl (simplicialJoin K P) P ≫ m = cMap ≫ f := by
    change simplicialJoinInl (simplicialJoin K P) P ≫
      ((simplicialJoinAssociator K P P).hom ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ edgeIso.hom) ≫ edgeMap) = _
    rw [← Category.assoc, simplicialJoinInl_comp_associator, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp]
    change simplicialJoinBifunctor.map
      (𝟙 K ×ₘ (simplicialJoinInl P P ≫ (simplicialJoinStdIso 0 0).hom)) ≫ edgeMap = _
    rw [simplicialJoinStdIso_zero_zero_inl, edgeSrc]
  have hmRestrict : j ≫ m = b := by
    change simplicialJoinBifunctor.map (simplicialJoinInl K P ×ₘ 𝟙 P) ≫
      ((simplicialJoinAssociator K P P).hom ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ edgeIso.hom) ≫ edgeMap) = _
    rw [← Category.assoc, simplicialJoinMapInl_comp_associator, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp]
    change simplicialJoinBifunctor.map
      (𝟙 K ×ₘ (simplicialJoinInr P P ≫ (simplicialJoinStdIso 0 0).hom)) ≫ edgeMap = _
    rw [simplicialJoinStdIso_zero_zero_inr, edgeTgt]
  have hmRight : simplicialJoinInr (simplicialJoin K P) P ≫ m = yMap := by
    have hj : simplicialJoinInr K P ≫ j = simplicialJoinInr (simplicialJoin K P) P := by
      simpa only [Category.id_comp] using simplicialJoinInr_naturality i (𝟙 P)
    rw [← hj, Category.assoc, hmRestrict]
    exact Under.w a
  let M : (simplicialJoinUnderRight P).obj (simplicialJoin K P) ⟶ Under.mk yMap :=
    Under.homMk m hmRight
  let mSlice : simplicialJoin K P ⟶ leftJoinExtensions yMap :=
    adj.homEquiv (simplicialJoin K P) (Under.mk yMap) M
  have hmSlice : i ≫ mSlice = dSlice := by
    change i ≫ adj.homEquiv (simplicialJoin K P) (Under.mk yMap) M = _
    rw [← adj.homEquiv_naturality_left,
      show (simplicialJoinUnderRight P).map i ≫ M = a from Under.UnderMorphism.ext hmRestrict]
    exact (adj.homEquiv K (Under.mk yMap)).apply_symm_apply _
  let cone : simplicialJoin K P ⟶ pullback f q :=
    pullback.lift cMap mSlice
      (hmLeft.symm.trans (simplicialJoinUnderRight_homEquiv_projection M).symm)
  refine ⟨cone, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, show cone ≫ pullback.fst f q = cMap from pullback.lift_fst _ _ _]
    exact hcLeft
  · rw [Category.assoc, show cone ≫ pullback.snd f q = mSlice from pullback.lift_snd _ _ _]
    exact hmSlice

end LeanFormalizations.Quasicategories
