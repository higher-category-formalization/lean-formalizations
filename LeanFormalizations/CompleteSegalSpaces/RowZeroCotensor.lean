module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMappingSpaces

/-!
# Zero rows of vertically discrete cotensors

The vertically discrete functor preserves products. Its adjunction with
zero row therefore identifies the zero row of an ambient cotensor with
the exponential of the zero row by the same simplicial weight. The
transposition formula identifies the comparison with the product map
used for the change of enrichment in Riehl–Verity,
*Elements of ∞-Category Theory*, A.4.6 and E.1.3(i).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (prodComparison prodComparisonIso prodComparisonNatIso)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Zero row commutes with the ambient cotensor by a vertically discrete
simplicial weight, naturally in the target simplicial space. -/
noncomputable def rowZeroVerticallyDiscreteCotensorIso (K : SSet.{u}) :
    ihom (verticallyDiscrete.obj K) ⋙ rowZero ≅ rowZero ⋙ ihom K :=
  ((verticallyDiscreteAdjRowZero.comp (ihom.adjunction (verticallyDiscrete.obj K))).ofNatIsoLeft
    (prodComparisonNatIso verticallyDiscrete K).symm).rightAdjointUniq
      ((ihom.adjunction K).comp verticallyDiscreteAdjRowZero)

set_option backward.isDefEq.respectTransparency false in
/-- The actual uncurried comparison transposes the original uncurried family
after the vertically discrete product comparison. -/
theorem rowZeroVerticallyDiscreteCotensorIso_uncurry (K L : SSet.{u})
    (V : SimplicialObject SSet.{u})
    (f : L ⟶ rowZero.obj ((ihom (verticallyDiscrete.obj K)).obj V)) :
    uncurry (f ≫ (rowZeroVerticallyDiscreteCotensorIso K).hom.app V) =
      verticallyDiscreteAdjRowZero.homEquiv (K ⊗ L) V
        (prodComparison verticallyDiscrete K L ≫
          uncurry ((verticallyDiscreteAdjRowZero.homEquiv L ((ihom (verticallyDiscrete.obj K)).obj V)).symm f)) := by
  let a := verticallyDiscreteAdjRowZero.{u}
  let c := ihom.adjunction (verticallyDiscrete.obj K)
  let d := ihom.adjunction K
  let p := prodComparisonNatIso verticallyDiscrete K
  let b := (a.comp c).ofNatIsoLeft p.symm
  let e := d.comp a
  let h := (rowZeroVerticallyDiscreteCotensorIso K).hom.app V
  have hh : (e.homEquiv (rowZero.obj ((ihom (verticallyDiscrete.obj K)).obj V)) V).symm h =
      b.counit.app V :=
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app b e V
  have hf : (e.homEquiv L V).symm (f ≫ h) = (b.homEquiv L V).symm f := by
    rw [e.homEquiv_naturality_left_symm, hh]
    exact (b.homEquiv_counit (g := f)).symm
  apply (a.homEquiv (K ⊗ L) V).symm.injective
  rw [Equiv.symm_apply_apply]
  change (a.homEquiv (K ⊗ L) V).symm (uncurry (f ≫ h)) =
    prodComparison verticallyDiscrete K L ≫
      uncurry ((a.homEquiv L ((ihom (verticallyDiscrete.obj K)).obj V)).symm f)
  dsimp only [b, e] at hf
  rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv,
    Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply] at hf
  exact hf

-- Both parameters vary in the product of two walking arrows. Uncurrying
-- the comparison recovers its full product family in the zero row.
set_option backward.isDefEq.respectTransparency false in
noncomputable example :
    let K := (Δ[1] : SSet.{0})
    let V := verticallyDiscrete.obj (K ⊗ K)
    let p := prodComparisonIso verticallyDiscrete K K
    let f := verticallyDiscreteAdjRowZero.homEquiv K ((ihom (verticallyDiscrete.obj K)).obj V)
      (curry p.inv)
    uncurry (f ≫ (rowZeroVerticallyDiscreteCotensorIso K).hom.app V) =
      verticallyDiscreteAdjRowZero.unit.app (K ⊗ K) := by
  intro K V p f
  rw [rowZeroVerticallyDiscreteCotensorIso_uncurry]
  change verticallyDiscreteAdjRowZero.homEquiv (K ⊗ K) V
    (p.hom ≫ uncurry ((verticallyDiscreteAdjRowZero.homEquiv K
      ((ihom (verticallyDiscrete.obj K)).obj V)).symm
        (verticallyDiscreteAdjRowZero.homEquiv K ((ihom (verticallyDiscrete.obj K)).obj V)
          (curry p.inv)))) = _
  rw [Equiv.symm_apply_apply, uncurry_curry, p.hom_inv_id, Adjunction.homEquiv_id]

end LeanFormalizations.CompleteSegalSpaces
