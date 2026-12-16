module

import LeanFormalizations.Quasicategories.KappaFilteredProducts
import LeanFormalizations.Quasicategories.KappaRightExactPointTest
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-! Regression cases for the point-overcategory test in HTT Proposition 5.3.2.5. -/

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

example {C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ) :
    IsKappaRightExact (𝟙 C) κ := by
  let : C.Quasicategory := hC.quasicategory
  exact (isKappaRightExact_iff_pointOvercategoryPullback hC.isRegular (𝟙 C)).2
    (isKappaRightExact_of_isIso hC.isRegular (𝟙 C)).pointOvercategoryPullback

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (e : C ≅ D) : IsKappaRightExact e.hom κ :=
  (isKappaRightExact_iff_pointOvercategoryPullback hκ e.hom).2
    (isKappaRightExact_of_isIso hκ e.hom).pointOvercategoryPullback

example {C D : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} (hD : IsKappaFiltered D κ) :
    IsKappaRightExact (prod.fst : C ⨯ D ⟶ C) κ := by
  have h := isKappaRightExact_prodFst (C := C) hD
  let : (C ⨯ D).Quasicategory := h.sourceQuasicategory
  exact (isKappaRightExact_iff_pointOvercategoryPullback hD.isRegular prod.fst).2
    h.pointOvercategoryPullback

-- The empty diagram would force a vertex in the pullback and hence in the empty source.
example {κ : Cardinal.{v}} (y : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ¬ IsKappaFiltered
      (pullback (SSet.boundary.{u} 0).ι
        (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Δ[0]))) κ := by
  intro h
  let A := (∂Δ[0] : SSet.{u})
  let f := (SSet.boundary.{u} 0).ι
  let q := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Δ[0])
  have initialA : IsInitial A := by
    change IsInitial (∂Δ[0] : SSet.{u})
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  have hA : IsKappaSmall A Cardinal.aleph0.{v} :=
    (isKappaSmall_aleph0_iff (∂Δ[0] : SSet.{u})).2 inferInstance
  obtain ⟨c, _⟩ := h.extend (hA.of_le h.isRegular.aleph0_le) (initialA.to (pullback f q))
  let z := SSet.yonedaEquiv (simplicialJoinInr A Δ[0] ≫ c ≫ pullback.fst f q)
  simpa [SSet.boundary_zero] using z.property

end LeanFormalizations.Quasicategories
