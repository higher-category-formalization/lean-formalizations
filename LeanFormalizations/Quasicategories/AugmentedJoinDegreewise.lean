module

public import LeanFormalizations.Quasicategories.JoinCutIndex
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct Simplicial

universe u

namespace LeanFormalizations.Quasicategories.Cisinski3411
open AugmentedSimplexCategory

local notation "joinUnit" => augmentedOrdinalSum.lanUnit

/-!
# Arbitrary augmented join, including degree minus one

The ordinary degreewise receiver uses terminal augmentations. The existing
cut-finality result is already for all augmented ordinals; retain that
same actual pointwise Kan extension and allow arbitrary augmented inputs.
A cut c counts the vertices of its left block, so the two degrees are
c - 1 and (vertexCount K - c) - 1, including each empty block.
-/

/-- The product of the two augmented values for a specified cut at any augmented ordinal. -/
abbrev augmentedCutTerms (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory)
    (c : Fin (vertexCount K + 1)) : Type u :=
  let j := joinCutObject K c
  X.obj j.left.1 × Y.obj j.left.2

theorem augmentedCutTerms_eq (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory)
    (c : Fin (vertexCount K + 1)) :
    augmentedCutTerms X Y K c =
      (X.obj (op (ofVertexCount c.val)) ×
        Y.obj (op (ofVertexCount (vertexCount K - c.val)))) := by
  exact congrArg (fun z ↦ X.obj z.1 ×
    Y.obj z.2) (joinCutObject_left K c)

private noncomputable abbrev augmentedDegreeExtension (X Y : AugmentedSSet.{u}) :
    augmentedOrdinalSum.LeftExtension (X ⊠ Y) :=
  CategoryTheory.Functor.LeftExtension.mk (augmentedJoinBifunctor.obj (X, Y))
    ((joinUnit).app (X ⊠ Y))

private noncomputable def augmentedDegreeCofan (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory) :
    Cofan (augmentedCutTerms X Y K) :=
  let G := CostructuredArrow.proj augmentedOrdinalSum (op K) ⋙
    (X ⊠ Y)
  let e := Discrete.compNatIsoDiscrete (joinCutObject K) G
  (Cocone.precompose e.inv).obj (((augmentedDegreeExtension X Y).coconeAt (op K)).whisker
    (joinCutFunctor K))

private noncomputable def augmentedDegreeCofan_isColimit (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory) :
    IsColimit (augmentedDegreeCofan X Y K) := by
  have : (joinCutFunctor K).Final := joinCutFunctor_final K
  let t := (augmentedDegreeExtension X Y).coconeAt (op K)
  let e := Discrete.compNatIsoDiscrete (joinCutObject K)
    (CostructuredArrow.proj augmentedOrdinalSum (op K) ⋙
      (X ⊠ Y))
  exact (IsColimit.precomposeHomEquiv e.symm (t.whisker (joinCutFunctor K))).symm
    ((CategoryTheory.Functor.Final.isColimitWhiskerEquiv (joinCutFunctor K) t).symm
      (augmentedJoinIsPointwiseLeftKanExtension X Y (op K)))

/-- The simplices of the actual join are products of augmented simplices indexed by a cut. -/
noncomputable def augmentedDegreeEquiv (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory) :
    (Σ c : Fin (vertexCount K + 1), augmentedCutTerms X Y K c) ≃ (augmentedJoinBifunctor.obj (X, Y)).obj (op K) :=
  CofanTypes.equivOfIsColimit ((Cofan.isColimit_cofanTypes_iff (augmentedDegreeCofan X Y K)).2
    ⟨augmentedDegreeCofan_isColimit X Y K⟩)

/-- The inclusion of a summand of the degreewise join is the actual Kan extension cocone map. -/
theorem augmentedDegreeEquiv_mk (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory)
    (c : Fin (vertexCount K + 1)) (p : augmentedCutTerms X Y K c) :
    augmentedDegreeEquiv X Y K ⟨c, p⟩ =
      (((joinUnit).app (X ⊠ Y)).app
          (joinCutObject K c).left ≫
        (augmentedJoinBifunctor.obj (X, Y)).map
          (joinCutObject K c).hom) p := by
  unfold augmentedDegreeEquiv augmentedDegreeCofan
  rfl

/-- A map on either input acts on that factor in its own summand, preserving the cut. -/
theorem augmentedDegreeEquiv_map {X Y X' Y' : AugmentedSSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (K : AugmentedSimplexCategory) (c : Fin (vertexCount K + 1)) (p : augmentedCutTerms X Y K c) :
    (augmentedJoinBifunctor.map (f ×ₘ g)).app (op K) (augmentedDegreeEquiv X Y K ⟨c, p⟩) =
      augmentedDegreeEquiv X' Y' K ⟨c,
        (f.app (joinCutObject K c).left.1 p.1,
          g.app (joinCutObject K c).left.2 p.2)⟩ := by
  rw [augmentedDegreeEquiv_mk, augmentedDegreeEquiv_mk]
  let j := joinCutObject K c
  let h := f ×ₘ g
  let H := (externalProductBifunctor _ _ _).map h
  let J := augmentedJoinBifunctor.obj (X, Y)
  let J' := augmentedJoinBifunctor.obj (X', Y')
  let t : J ⟶ J' := augmentedJoinBifunctor.map h
  let u₀ : X ⊠ Y ⟶ augmentedOrdinalSum ⋙ J :=
    (joinUnit).app _
  let u₁ : X' ⊠ Y' ⟶ augmentedOrdinalSum ⋙ J' :=
    (joinUnit).app _
  let s := (augmentedDegreeExtension X Y).coconeAt (op K)
  let s' := (augmentedDegreeExtension X' Y').coconeAt (op K)
  change t.app _ (s.ι.app j p) = s'.ι.app j (H.app j.left p)
  have comm : s.ι.app j ≫ t.app _ = H.app j.left ≫ s'.ι.app j := by
    have hunit : H.app j.left ≫ u₁.app j.left =
        u₀.app j.left ≫ t.app (augmentedOrdinalSum.obj j.left) :=
      CategoryTheory.NatTrans.congr_app ((joinUnit).naturality H) j.left
    change (u₀.app j.left ≫ J.map j.hom) ≫ t.app _ =
      H.app j.left ≫ (u₁.app j.left ≫ J'.map j.hom)
    calc
      (u₀.app j.left ≫ J.map j.hom) ≫ t.app _ =
          u₀.app j.left ≫ (J.map j.hom ≫ t.app _) := Category.assoc _ _ _
      _ = u₀.app j.left ≫ (t.app _ ≫ J'.map j.hom) :=
        congrArg (fun k ↦ u₀.app j.left ≫ k) (t.naturality j.hom)
      _ = (u₀.app j.left ≫ t.app _) ≫ J'.map j.hom := (Category.assoc _ _ _).symm
      _ = (H.app j.left ≫ u₁.app j.left) ≫ J'.map j.hom :=
        congrArg (fun k ↦ k ≫ J'.map j.hom) hunit.symm
      _ = H.app j.left ≫ (u₁.app j.left ≫ J'.map j.hom) := Category.assoc _ _ _
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) comm p

/-- The literal left and right values at the two blocks of an augmented ordinal. -/
abbrev literalCutTerms (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory)
    (c : Fin (vertexCount K + 1)) : Type u :=
  X.obj (op (ofVertexCount c.val)) × Y.obj (op (ofVertexCount (vertexCount K - c.val)))

/-- The original degreewise coproduct formula, in all augmented degrees,
for the actual previously defined Day join. -/
noncomputable def literalAugmentedJoinDegreeEquiv
    (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory) :
    (Σ c : Fin (vertexCount K + 1), literalCutTerms X Y K c) ≃
      (augmentedJoinBifunctor.obj (X, Y)).obj (op K) :=
  (Equiv.sigmaCongrRight fun c =>
    Equiv.cast (augmentedCutTerms_eq X Y K c).symm).trans
      (augmentedDegreeEquiv X Y K)

/-- Its summand inclusion is the actual pointwise Kan extension map. -/
theorem literalAugmentedJoinDegreeEquiv_mk
    (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory)
    (c : Fin (vertexCount K + 1)) (p : literalCutTerms X Y K c) :
    literalAugmentedJoinDegreeEquiv X Y K ⟨c, p⟩ =
      (((joinUnit).app (X ⊠ Y)).app (joinCutObject K c).left ≫
        (augmentedJoinBifunctor.obj (X, Y)).map (joinCutObject K c).hom)
          (cast (augmentedCutTerms_eq X Y K c).symm p) :=
  augmentedDegreeEquiv_mk X Y K c (cast (augmentedCutTerms_eq X Y K c).symm p)

private theorem map_cast_product {X Y X' Y' : AugmentedSSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y')
    {a b : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ} (h : a = b)
    (p : X.obj b.1 × Y.obj b.2) :
    (f.app a.1 (cast (congrArg (fun z => X.obj z.1 × Y.obj z.2) h).symm p).1,
      g.app a.2 (cast (congrArg (fun z => X.obj z.1 × Y.obj z.2) h).symm p).2) =
      cast (congrArg (fun z => X'.obj z.1 × Y'.obj z.2) h).symm
        (f.app b.1 p.1, g.app b.2 p.2) := by
  cases h
  rfl

/-- Naturality in both actual augmented inputs, on the literal summands. -/
theorem literalAugmentedJoinDegreeEquiv_map
    {X Y X' Y' : AugmentedSSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (K : AugmentedSimplexCategory) (c : Fin (vertexCount K + 1))
    (p : literalCutTerms X Y K c) :
    (augmentedJoinBifunctor.map (f ×ₘ g)).app (op K)
        (literalAugmentedJoinDegreeEquiv X Y K ⟨c, p⟩) =
      literalAugmentedJoinDegreeEquiv X' Y' K ⟨c,
        (f.app (op (ofVertexCount c.val)) p.1,
          g.app (op (ofVertexCount (vertexCount K - c.val))) p.2)⟩ := by
  exact (augmentedDegreeEquiv_map f g K c
      (cast (augmentedCutTerms_eq X Y K c).symm p)).trans
    (congrArg (fun q : augmentedCutTerms X' Y' K c =>
      augmentedDegreeEquiv X' Y' K ⟨c, q⟩)
      (map_cast_product f g (joinCutObject_left K c) p))

end LeanFormalizations.Quasicategories.Cisinski3411
