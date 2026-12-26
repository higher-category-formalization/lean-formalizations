module

public import LeanFormalizations.InfinityCosmos.QuasicategoryProducts
public import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
public import Mathlib.CategoryTheory.Pi.Basic

import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-!
# Homotopy categories of small products of quasicategories

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 1.1.12 and the first
step of Proposition 1.4.5(i). The projections of any limiting fan induce a
functor to the product of the homotopy categories. The degreewise product
property gives the bijection on vertices and assembles both edge
representatives and the triangles witnessing equality of their classes.

The proof uses Mathlib's
[homotopy category of a 2-truncation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L392-L400)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro
and Emily Riehl), and the [description of arrows by edge homotopy classes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean#L190-L255)
by Julian Komaromy and Joël Riou (copyright (c) 2025 Julian Komaromy).
The degreewise calculation uses the [limit fan API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L108-L125)
by Kim Morrison and Bhavik Mehta (copyright (c) 2018 Kim Morrison) and the
[simplicial Yoneda comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L303-L313)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison).
The comparison functor uses [dependent products of categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Pi/Basic.lean#L181-L193)
by Simon Hudon and Kim Morrison (copyright (c) 2020 Kim Morrison).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories.HomotopyCategoryProducts

noncomputable section

variable {ι : Type v} {X : ι → SSet.{u}} (c : Fan X)

/-- The functor induced by the projections of a fan of simplicial sets. -/
def projectionFunctor : c.pt.HomotopyCategory ⥤ ((i : ι) → (X i).HomotopyCategory) :=
  Functor.pi' (fun i ↦ SSet.mapHomotopyCategory (c.proj i))

/-- The comparison acts on objects by the given projections. -/
theorem projectionFunctor_obj_apply (x : c.pt.HomotopyCategory) (i : ι) :
    (projectionFunctor c).obj x i = (SSet.mapHomotopyCategory (c.proj i)).obj x := rfl

/-- The comparison acts on arrows by the given projections. -/
theorem projectionFunctor_map_apply {x y : c.pt.HomotopyCategory} (f : x ⟶ y) (i : ι) :
    (projectionFunctor c).map f i = (SSet.mapHomotopyCategory (c.proj i)).map f := rfl

private theorem simplex_bijective (hc : IsLimit c) (n : SimplexCategory) :
    Function.Bijective (fun x : c.pt.obj (op n) ↦ fun i ↦ (c.proj i).app (op n) x) := by
  constructor
  · intro x y h
    apply SSet.yonedaEquiv.symm.injective
    apply Fan.IsLimit.hom_ext hc
    intro i
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrFun h i
  · intro x
    refine ⟨SSet.yonedaEquiv (Fan.IsLimit.lift hc (fun i ↦ SSet.yonedaEquiv.symm (x i))), ?_⟩
    funext i
    change (c.proj i).app (op n)
      (SSet.yonedaEquiv (Fan.IsLimit.lift hc (fun j ↦ SSet.yonedaEquiv.symm (x j)))) = x i
    rw [← SSet.yonedaEquiv_comp, Fan.IsLimit.fac, Equiv.apply_symm_apply]

/-- The comparison for a limiting fan is bijective on objects. -/
theorem projectionFunctor_obj_bijective (hc : IsLimit c) : Function.Bijective (projectionFunctor c).obj := by
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    apply congrArg HomotopyCategory.mk
    apply (simplex_bijective c hc ⦋0⦌).injective
    funext i
    exact congrArg HomotopyCategory.objEquiv (congrFun h i)
  · intro x
    obtain ⟨v, hv⟩ := (simplex_bijective c hc ⦋0⦌).surjective
      (fun i ↦ HomotopyCategory.objEquiv (x i))
    refine ⟨HomotopyCategory.mk v, ?_⟩
    funext i
    apply HomotopyCategory.objEquiv.injective
    exact congrFun hv i

private theorem compStruct_id_of_homMk_eq {P : SSet.{u}} [P.Quasicategory]
    {x y : P _⦋0⦌} {e f : P.Edge x y} (h : HomotopyCategory.homMk e = HomotopyCategory.homMk f) :
    Nonempty (Edge.CompStruct e (Edge.id y) f) := by
  have map_homMk (a : P.Edge x y) :
      (toEdgeHomotopyCategory P).map (HomotopyCategory.homMk a) =
        Truncated.HomotopyCategory₂.homMk a.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _
      (fun z ↦ Truncated.HomotopyCategory₂.homMk_id (.mk z))
      (fun t ↦ t.homotopyCategory₂_fac) a.toTruncated
  have hClass := (map_homMk e).symm.trans ((congrArg (toEdgeHomotopyCategory P).map h).trans (map_homMk f))
  obtain ⟨t⟩ : Truncated.HomotopicL e.toTruncated f.toTruncated := Quotient.exact hClass
  exact ⟨Edge.CompStruct.ofTruncated t⟩

/-- For a limiting fan of quasicategories the actual comparison is bijective
on each hom-set. -/
theorem projectionFunctor_map_bijective (hc : IsLimit c) (hX : ∀ i, (X i).Quasicategory)
    (x y : c.pt.HomotopyCategory) :
    Function.Bijective ((projectionFunctor c).map (X := x) (Y := y)) := by
  let : ∀ i, (X i).Quasicategory := hX
  let : c.pt.Quasicategory :=
    ObjectProperty.prop_of_isLimit SSet.Quasicategory hc (fun i ↦ hX i.as)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  constructor
  · intro a b h
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom a
    obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom b
    have hs (i : ι) : Nonempty (Edge.CompStruct (e.map (c.proj i))
        (Edge.id ((c.proj i).app _ y)) (f.map (c.proj i))) := by
      apply compStruct_id_of_homMk_eq
      exact congrFun h i
    let t (i : ι) := (hs i).some
    obtain ⟨z, hz⟩ := (simplex_bijective c hc ⦋2⦌).surjective (fun i ↦ (t i).simplex)
    have h₂ : c.pt.δ 2 z = e.edge := by
      apply (simplex_bijective c hc ⦋1⦌).injective
      funext i
      exact (δ_naturality_apply (c.proj i) 2 z).trans
        ((congrArg ((X i).δ 2) (congrFun hz i)).trans (t i).d₂)
    have h₀ : c.pt.δ 0 z = (Edge.id y).edge := by
      apply (simplex_bijective c hc ⦋1⦌).injective
      funext i
      exact (δ_naturality_apply (c.proj i) 0 z).trans
        (((congrArg ((X i).δ 0) (congrFun hz i)).trans (t i).d₀).trans
          (congrArg Edge.edge (Edge.map_id y (c.proj i))).symm)
    have h₁ : c.pt.δ 1 z = f.edge := by
      apply (simplex_bijective c hc ⦋1⦌).injective
      funext i
      exact (δ_naturality_apply (c.proj i) 1 z).trans
        ((congrArg ((X i).δ 1) (congrFun hz i)).trans (t i).d₁)
    exact (Category.comp_id (HomotopyCategory.homMk e)).symm.trans
      ((congrArg (HomotopyCategory.homMk e ≫ ·) (HomotopyCategory.homMk_id y).symm).trans
        (HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk z h₂ h₀ h₁)))
  · intro a
    have hs (i : ι) := exists_edge_of_homotopyCategory_hom (a i)
    let t (i : ι) := (hs i).choose
    obtain ⟨z, hz⟩ := (simplex_bijective c hc ⦋1⦌).surjective (fun i ↦ (t i).edge)
    have hx : c.pt.δ 1 z = x := by
      apply (simplex_bijective c hc ⦋0⦌).injective
      funext i
      exact (δ_naturality_apply (c.proj i) 1 z).trans
        ((congrArg ((X i).δ 1) (congrFun hz i)).trans (t i).src_eq)
    have hy : c.pt.δ 0 z = y := by
      apply (simplex_bijective c hc ⦋0⦌).injective
      funext i
      exact (δ_naturality_apply (c.proj i) 0 z).trans
        ((congrArg ((X i).δ 0) (congrFun hz i)).trans (t i).tgt_eq)
    let e := Edge.mk z hx hy
    refine ⟨HomotopyCategory.homMk e, ?_⟩
    funext i
    have hi : e.map (c.proj i) = t i := Edge.ext (congrFun hz i)
    exact (congrArg HomotopyCategory.homMk hi).trans (hs i).choose_spec

end

end LeanFormalizations.Quasicategories.HomotopyCategoryProducts
