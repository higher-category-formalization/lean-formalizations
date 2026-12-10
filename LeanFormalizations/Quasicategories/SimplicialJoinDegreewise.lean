module

public import LeanFormalizations.Quasicategories.JoinCutIndex
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Simplices in the simplicial join

In an ordinary degree, the join of HTT Definition 1.2.8.1 is the disjoint
union of products of simplices over all cuts of that degree's vertices.
This computes the join defined by the actual left Kan extension. Each
empty segment is evaluated using the singleton augmentation.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

local notation "ordinal" d => (WithInitial.of (Opposite.unop d) : AugmentedSimplexCategory)
local notation "joinUnit" => augmentedOrdinalSum.lanUnit

/-- The product of the two augmented values for a specified cut in an ordinary degree. -/
abbrev simplicialJoinCutTerms (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) : Type u :=
  let j := joinCutObject (ordinal d) c
  (terminalAugmentation.obj X).obj j.left.1 × (terminalAugmentation.obj Y).obj j.left.2

theorem simplicialJoinCutTerms_eq (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) :
    simplicialJoinCutTerms X Y d c =
      ((terminalAugmentation.obj X).obj (op (ofVertexCount c.val)) ×
        (terminalAugmentation.obj Y).obj (op (ofVertexCount (d.unop.len + 1 - c.val)))) := by
  exact congrArg (fun z ↦ (terminalAugmentation.obj X).obj z.1 ×
    (terminalAugmentation.obj Y).obj z.2) (joinCutObject_left (ordinal d) c)

private noncomputable abbrev joinDegreeExtension (X Y : SSet.{u}) :
    augmentedOrdinalSum.LeftExtension (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y) :=
  Functor.LeftExtension.mk (augmentedJoinBifunctor.obj (terminalAugmentation.obj X,
      terminalAugmentation.obj Y))
    ((joinUnit).app (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y))

private noncomputable def joinDegreeCofan (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    Cofan (simplicialJoinCutTerms X Y d) :=
  let G := CostructuredArrow.proj augmentedOrdinalSum (op (ordinal d)) ⋙
    (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y)
  let e := Discrete.compNatIsoDiscrete (joinCutObject (ordinal d)) G
  (Cocone.precompose e.inv).obj (((joinDegreeExtension X Y).coconeAt (op (ordinal d))).whisker
    (joinCutFunctor (ordinal d)))

private noncomputable def joinDegreeCofan_isColimit (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    IsColimit (joinDegreeCofan X Y d) := by
  let K := ordinal d
  have : (joinCutFunctor K).Final := joinCutFunctor_final K
  let t := (joinDegreeExtension X Y).coconeAt (op K)
  let e := Discrete.compNatIsoDiscrete (joinCutObject K)
    (CostructuredArrow.proj augmentedOrdinalSum (op K) ⋙
      (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y))
  exact (IsColimit.precomposeHomEquiv e.symm (t.whisker (joinCutFunctor K))).symm
    ((Functor.Final.isColimitWhiskerEquiv (joinCutFunctor K) t).symm
      (augmentedJoinIsPointwiseLeftKanExtension
        (terminalAugmentation.obj X) (terminalAugmentation.obj Y) (op K)))

/-- The simplices of the actual join are products of augmented simplices indexed by a cut. -/
noncomputable def simplicialJoinDegreeEquiv (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    (Σ c : Fin (d.unop.len + 2), simplicialJoinCutTerms X Y d c) ≃ (simplicialJoin X Y).obj d :=
  CofanTypes.equivOfIsColimit ((Cofan.isColimit_cofanTypes_iff (joinDegreeCofan X Y d)).2
    ⟨joinDegreeCofan_isColimit X Y d⟩)

/-- The inclusion of a summand of the degreewise join is the actual Kan extension cocone map. -/
theorem simplicialJoinDegreeEquiv_mk (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (c : Fin (d.unop.len + 2)) (p : simplicialJoinCutTerms X Y d c) :
    simplicialJoinDegreeEquiv X Y d ⟨c, p⟩ =
      (((joinUnit).app (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y)).app
          (joinCutObject (ordinal d) c).left ≫
        (augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y)).map
          (joinCutObject (ordinal d) c).hom) p := by
  unfold simplicialJoinDegreeEquiv joinDegreeCofan
  rfl

/-- A map on either input acts on that factor in its own summand, preserving the cut. -/
theorem simplicialJoinDegreeEquiv_map {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) (p : simplicialJoinCutTerms X Y d c) :
    (simplicialJoinBifunctor.map (f ×ₘ g)).app d (simplicialJoinDegreeEquiv X Y d ⟨c, p⟩) =
      simplicialJoinDegreeEquiv X' Y' d ⟨c,
        ((terminalAugmentation.map f).app (joinCutObject (ordinal d) c).left.1 p.1,
          (terminalAugmentation.map g).app (joinCutObject (ordinal d) c).left.2 p.2)⟩ := by
  rw [simplicialJoinDegreeEquiv_mk, simplicialJoinDegreeEquiv_mk]
  let j := joinCutObject (ordinal d) c
  let h := terminalAugmentation.map f ×ₘ terminalAugmentation.map g
  let H := (externalProductBifunctor _ _ _).map h
  let J := augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y)
  let J' := augmentedJoinBifunctor.obj (terminalAugmentation.obj X', terminalAugmentation.obj Y')
  let t : J ⟶ J' := augmentedJoinBifunctor.map h
  let u₀ : terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y ⟶ augmentedOrdinalSum ⋙ J :=
    (joinUnit).app _
  let u₁ : terminalAugmentation.obj X' ⊠ terminalAugmentation.obj Y' ⟶ augmentedOrdinalSum ⋙ J' :=
    (joinUnit).app _
  let s := (joinDegreeExtension X Y).coconeAt (op (ordinal d))
  let s' := (joinDegreeExtension X' Y').coconeAt (op (ordinal d))
  change t.app _ (s.ι.app j p) = s'.ι.app j (H.app j.left p)
  have comm : s.ι.app j ≫ t.app _ = H.app j.left ≫ s'.ι.app j := by
    have hunit : H.app j.left ≫ u₁.app j.left =
        u₀.app j.left ≫ t.app (augmentedOrdinalSum.obj j.left) :=
      NatTrans.congr_app ((joinUnit).naturality H) j.left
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

private def pointSimplex (n : ℕ) : (Δ[0] : SSet.{u}).obj (op ⦋n⦌) :=
  SSet.stdSimplex.const 0 0 (op ⦋n⦌)

-- In degree one the first and last cuts contribute the original degree-one simplex.
example : Nonempty (simplicialJoinCutTerms (Δ[0] : SSet.{u}) Δ[0] (op ⦋1⦌) 0) := by
  rw [simplicialJoinCutTerms_eq]
  exact ⟨(PUnit.unit, pointSimplex 1)⟩

example : Nonempty (simplicialJoinCutTerms (Δ[0] : SSet.{u}) Δ[0] (op ⦋1⦌) 2) := by
  rw [simplicialJoinCutTerms_eq]
  exact ⟨(pointSimplex 1, PUnit.unit)⟩

private def mixedPoint : simplicialJoinCutTerms (Δ[0] : SSet.{u}) Δ[0] (op ⦋1⦌) 1 := by
  rw [simplicialJoinCutTerms_eq]
  exact (pointSimplex 0, pointSimplex 0)

-- The nonidentity vertex map on the left factor keeps a mixed simplex at cut 1.
example :
    ((simplicialJoinDegreeEquiv (Δ[1] : SSet.{u}) Δ[0] (op ⦋1⦌)).symm
      ((simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0])).app (op ⦋1⦌)
        (simplicialJoinDegreeEquiv Δ[0] Δ[0] (op ⦋1⦌) ⟨1, mixedPoint⟩))).1 = 1 := by
  rw [simplicialJoinDegreeEquiv_map, Equiv.symm_apply_apply]

end LeanFormalizations.Quasicategories
