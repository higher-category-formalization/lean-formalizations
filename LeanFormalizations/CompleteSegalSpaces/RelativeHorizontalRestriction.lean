module

public import LeanFormalizations.CompleteSegalSpaces.Products

import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction

/-!
# Relative horizontal weighted restriction

For a map of simplicial spaces, the relative restriction compares the
restricted source family with the whole image family in the target.
The simplicial Yoneda isomorphisms identify relative restriction along
a boundary with the actual relative Reedy matching map. This is the
weighted form of the matching test in Riehl–Verity,
*Elements of ∞-Category Theory*, C.5.5, E.1.3 and E.2.1.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {X Y : BisimplicialSet.{u}} {K L : SSet.{u}}

/-- The pullback of the `K`-weighted source and the `L`-weighted target
over the `K`-weighted target. -/
noncomputable abbrev relativeHorizontalRestrictionTarget (f : X ⟶ Y) (i : K ⟶ L) : SSet.{u} :=
  pullback (horizontalWeightedLimitMap f K) (horizontalRestriction Y i)

/-- Relative restriction retains the restricted source family and the
image of the whole family in the target. -/
noncomputable def relativeHorizontalRestriction (f : X ⟶ Y) (i : K ⟶ L) :
    horizontalWeightedLimit X L ⟶ relativeHorizontalRestrictionTarget f i :=
  pullback.lift (horizontalRestriction X i) (horizontalWeightedLimitMap f L)
    ((horizontalRestrictionNatTrans i).naturality f).symm

@[reassoc (attr := simp)]
theorem relativeHorizontalRestriction_fst (f : X ⟶ Y) (i : K ⟶ L) :
    relativeHorizontalRestriction f i ≫
      pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction Y i) =
    horizontalRestriction X i := by
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeHorizontalRestriction_snd (f : X ⟶ Y) (i : K ⟶ L) :
    relativeHorizontalRestriction f i ≫
      pullback.snd (horizontalWeightedLimitMap f K) (horizontalRestriction Y i) =
    horizontalWeightedLimitMap f L := by
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The boundary-weighted relative target identifies with the relative
matching object by simplicial Yoneda in the second pullback leg. -/
noncomputable def relativeHorizontalRestrictionBoundaryTargetIso (f : X ⟶ Y) (n : ℕ) :
    relativeHorizontalRestrictionTarget f (SSet.boundary n).ι ≅ relativeMatchingObject f n := by
  let g := horizontalWeightedLimitMap f (∂Δ[n] : SSet.{u})
  let i := (SSet.boundary.{u} n).ι
  let e := horizontalWeightedLimitStdSimplex Y n
  have h : horizontalRestriction Y i ≫ 𝟙 _ = e.hom ≫ matchingMap Y n := by
    simp [matchingMap, i, e]
  exact asIso (pullback.map g (horizontalRestriction Y i) g (matchingMap Y n)
    (𝟙 _) e.hom (𝟙 _) (by simp) h)

set_option backward.isDefEq.respectTransparency false in
/-- Relative restriction along a boundary is the actual Reedy matching arrow
under the simplicial Yoneda comparisons on its source and target. -/
noncomputable def relativeHorizontalRestrictionBoundaryArrowIso (f : X ⟶ Y) (n : ℕ) :
    Arrow.mk (relativeHorizontalRestriction f (SSet.boundary n).ι) ≅
      Arrow.mk (relativeMatchingMap f n) :=
  Arrow.isoMk (horizontalWeightedLimitStdSimplex X n)
    (relativeHorizontalRestrictionBoundaryTargetIso f n) (by
      apply pullback.hom_ext
      · simp [relativeHorizontalRestrictionBoundaryTargetIso, relativeMatchingMap, matchingMap]
      · simp [relativeHorizontalRestrictionBoundaryTargetIso, relativeMatchingMap,
          horizontalWeightedLimitStdSimplex_natural])

/-- A Reedy fibration is equivalently a map with Kan fibrations as its
relative weighted boundary restrictions in every horizontal degree. -/
theorem isReedyFibration_iff_relativeHorizontalRestriction_boundary (f : X ⟶ Y) :
    IsReedyFibration f ↔
      ∀ n, Fibration (relativeHorizontalRestriction f (SSet.boundary n).ι) := by
  constructor <;> intro h n
  · apply (SSet.modelCategoryQuillen.fibration_iff _).2
    exact ((fibrations SSet).arrow_mk_iso_iff (relativeHorizontalRestrictionBoundaryArrowIso f n)).2
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (h n))
  · apply (SSet.modelCategoryQuillen.fibration_iff _).2
    exact ((fibrations SSet).arrow_mk_iso_iff (relativeHorizontalRestrictionBoundaryArrowIso f n)).1
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (h n))

-- Restrict the walking arrow to its two endpoints while collapsing its
-- image to the target vertex. The comparison carries this actual simplex
-- to the same relative matching data.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (Δ[1] : SSet.{u})
    let X := verticallyDiscrete.obj K
    let c := SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (1 : Fin 2))
    let f := verticallyDiscrete.map c
    let i := (SSet.boundary.{u} 1).ι
    let d := op ⦋0⦌
    let a : (horizontalWeightedLimit X K).obj d := 𝟙 K
    let r := relativeHorizontalRestriction f i
    let e := relativeHorizontalRestrictionBoundaryArrowIso f 1
    f ≠ 𝟙 X ∧
      (r ≫ pullback.fst (horizontalWeightedLimitMap f ∂Δ[1]) (horizontalRestriction X i)).app d a = i ∧
      (r ≫ pullback.snd (horizontalWeightedLimitMap f ∂Δ[1]) (horizontalRestriction X i)).app d a = c ∧
      (r ≫ e.hom.right).app d a = (e.hom.left ≫ relativeMatchingMap f 1).app d a := by
  intro K X c f i d a r e
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hc : c = 𝟙 K := congrArg rowZero.map h
    change SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (1 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u}) at hc
    rw [← SSet.stdSimplex.map_id ⦋1⦌] at hc
    have hv := congrArg (fun j : ⦋1⦌ ⟶ ⦋1⦌ => j.toOrderHom (0 : Fin 2))
      (SSet.stdSimplex.map_injective hc)
    exact (by decide : (1 : Fin 2) ≠ 0) hv
  · change (relativeHorizontalRestriction f i ≫
      pullback.fst (horizontalWeightedLimitMap f ∂Δ[1]) (horizontalRestriction X i)).app d a = _
    rw [relativeHorizontalRestriction_fst]
    exact Category.comp_id i
  · change (relativeHorizontalRestriction f i ≫
      pullback.snd (horizontalWeightedLimitMap f ∂Δ[1]) (horizontalRestriction X i)).app d a = _
    rw [relativeHorizontalRestriction_snd]
    exact Category.id_comp c
  · exact congrArg (fun k => k.app d a) e.hom.w.symm

end LeanFormalizations.CompleteSegalSpaces
