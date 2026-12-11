module

public import LeanFormalizations.Quasicategories.KappaRightExact

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Filtered products and right exact projections

Inner horns and right cones in a product can be filled in each factor. The
pullback of the first projection along a right-fibration test is a product
with the second factor. Over a specified vertex, the identity in the point
overcategory exhibits that factor as a retract of the corresponding test
pullback. These are consequences of HTT Definitions 5.3.1.7 and 5.3.2.1
and the forward point-overcategory test of Proposition 5.3.2.5.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

private theorem quasicategory_prod (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    (C ⨯ D).Quasicategory := by
  constructor
  intro n i f hi₀ hiₙ
  obtain ⟨a, ha⟩ := SSet.Quasicategory.hornFilling hi₀ hiₙ (f ≫ prod.fst)
  obtain ⟨b, hb⟩ := SSet.Quasicategory.hornFilling hi₀ hiₙ (f ≫ prod.snd)
  exact ⟨prod.lift a b, prod.hom_ext (by simpa using ha) (by simpa using hb)⟩

/-- The product of two `κ`-filtered quasicategories is `κ`-filtered. -/
theorem IsKappaFiltered.prod {C D : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) (hD : IsKappaFiltered D κ) : IsKappaFiltered (C ⨯ D) κ where
  quasicategory := by
    let : C.Quasicategory := hC.quasicategory
    let : D.Quasicategory := hD.quasicategory
    exact quasicategory_prod C D
  isRegular := hC.isRegular
  extend hK f := by
    obtain ⟨a, ha⟩ := hC.extend hK (f ≫ prod.fst)
    obtain ⟨b, hb⟩ := hD.extend hK (f ≫ prod.snd)
    exact ⟨prod.lift a b, prod.hom_ext (by simpa using ha) (by simpa using hb)⟩

/-- The first projection is `κ`-right exact when its second factor is `κ`-filtered. -/
theorem isKappaRightExact_prodFst {C D : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hD : IsKappaFiltered D κ) : IsKappaRightExact (prod.fst : C ⨯ D ⟶ C) κ where
  sourceQuasicategory := by
    let : D.Quasicategory := hD.quasicategory
    exact quasicategory_prod C D
  targetQuasicategory := inferInstance
  isRegular := hD.isRegular
  baseChange p _ hE :=
    (isKappaFiltered_iff_of_iso (pullbackSymmetry prod.fst p ≪≫ pullbackProdFstIsoProd p D) κ).mpr
      (hE.prod hD)

/-- Over a quasicategory with a specified vertex, the projection is `κ`-right
exact if and only if the second factor is `κ`-filtered. -/
theorem isKappaRightExact_prodFst_iff {C D : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (x : C _⦋0⦌) : IsKappaRightExact (prod.fst : C ⨯ D ⟶ C) κ ↔ IsKappaFiltered D κ := by
  refine ⟨fun h ↦ ?_, isKappaRightExact_prodFst⟩
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let p := leftJoinExtensionsProjection a
  have hprod : IsKappaFiltered (leftJoinExtensions a ⨯ D) κ :=
    (isKappaFiltered_iff_of_iso (pullbackSymmetry prod.fst p ≪≫ pullbackProdFstIsoProd p D) κ).mp
      (h.pointOvercategoryPullback x)
  exact hprod.of_retract
    (prod.lift (SSet.const (pointOvercategoryIdentity x)) (𝟙 D)) prod.snd (prod.lift_snd _ _)

end LeanFormalizations.Quasicategories
