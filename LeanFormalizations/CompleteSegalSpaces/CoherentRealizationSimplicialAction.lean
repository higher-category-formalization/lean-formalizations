module

public import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationProjection

/-!
# The action of coherent realization on simplicial mapping spaces

The ambient realization–nerve adjunction induces the action of realization
by applying its unit inside the mapping-space comparison. Uncurrying gives
the realized parameterized family through the realization tensor comparison,
as in Riehl–Verity, *Elements of ∞-Category Theory*, A.4.6 and E.2.2(ii).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Coherent realization acts on the zero row of a simplicial-space internal
hom through the actual adjunction unit and the mapping-space comparison. -/
noncomputable def coherentRealizationSimplicialHomMap (X Y : SimplicialObject SSet.{u}) :
    rowZero.obj ((ihom X).obj Y) ⟶
      (ihom (coherentNerveRealization.obj X)).obj (coherentNerveRealization.obj Y) :=
  rowZero.map ((ihom X).map (coherentNerveAdjunction.unit.app Y)) ≫
    (coherentNerveMappingSpaceIso X).hom.app (coherentNerveRealization.obj Y)

set_option backward.isDefEq.respectTransparency false in
/-- The uncurried hom action realizes the actual family `X ⊗ vd(K) ⟶ Y`
after the inverse of the realization tensor comparison. -/
theorem coherentRealizationSimplicialHomMap_parameter
    {X Y : SimplicialObject SSet.{u}} {K : SSet.{u}}
    (w : K ⟶ rowZero.obj ((ihom X).obj Y)) :
    uncurry (w ≫ coherentRealizationSimplicialHomMap X Y) =
      (β_ K (coherentNerveRealization.obj X)).inv ≫
        (coherentNerveRealizationProjectionIso K).inv.app X ≫
        coherentNerveRealization.map ((β_ X (verticallyDiscrete.obj K)).inv) ≫
        coherentNerveRealization.map
          (uncurry ((verticallyDiscreteAdjRowZero.homEquiv K ((ihom X).obj Y)).symm w)) := by
  let R := coherentNerveRealization.{u}
  let N := coherentNerve.{u}
  let a := coherentNerveAdjunction.{u}
  let v := verticallyDiscreteAdjRowZero.{u}
  let η : Y ⟶ N.obj (R.obj Y) := a.unit.app Y
  let t : (ihom X).obj Y ⟶ (ihom X).obj (N.obj (R.obj Y)) := (ihom X).map η
  have hAdjunct :
      (v.homEquiv K ((ihom X).obj (N.obj (R.obj Y)))).symm (w ≫ rowZero.map t) =
        (v.homEquiv K ((ihom X).obj Y)).symm w ≫ t :=
    v.homEquiv_naturality_right_symm w t
  have hTriangle : R.map η ≫ a.counit.app (R.obj Y) = 𝟙 (R.obj Y) :=
    a.left_triangle_components Y
  change uncurry (w ≫ rowZero.map t ≫ (coherentNerveMappingSpaceIso X).hom.app (R.obj Y)) = _
  rw [← Category.assoc, coherentNerveMappingSpaceIso_hom_app_uncurry, hAdjunct]
  change (β_ K (R.obj X)).inv ≫ (coherentNerveRealizationProjectionIso K).inv.app X ≫
    R.map ((β_ X (verticallyDiscrete.obj K)).inv) ≫
    R.map (uncurry ((v.homEquiv K ((ihom X).obj Y)).symm w ≫ (ihom X).map η)) ≫
    a.counit.app (R.obj Y) = _
  simp only [uncurry_natural_right, R.map_comp, Category.assoc, hTriangle, Category.comp_id]
  rfl

-- Realization carries a walking-arrow family selecting a nonconstant face to
-- the same face after projecting to the parameter and recovering the target.
example (X : SimplicialObject SSet.{u}) :
    let K := (Δ[1] : SSet.{u})
    let k := SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 3))
    let p := snd X (verticallyDiscrete.obj K) ≫ verticallyDiscrete.map k
    let w := verticallyDiscreteAdjRowZero.homEquiv K _ (curry p)
    uncurry (w ≫ coherentRealizationSimplicialHomMap X (verticallyDiscrete.obj Δ[2])) ≫
        verticallyDiscreteRealizationIso.hom.app Δ[2] =
      snd (coherentNerveRealization.obj X) K ≫ k := by
  intro K k p w
  let R := coherentNerveRealization.{u}
  let e := verticallyDiscreteRealizationIso.{u}
  let P := coherentNerveRealizationProjectionIso K
  have hNaturality : R.map (verticallyDiscrete.map k) ≫ e.hom.app Δ[2] = e.hom.app K ≫ k :=
    e.hom.naturality k
  have hParameter : R.map ((β_ X (verticallyDiscrete.obj K)).inv) ≫ R.map p ≫ e.hom.app Δ[2] =
      P.hom.app X ≫ fst K (R.obj X) ≫ k := by
    rw [← R.map_comp_assoc]
    dsimp only [p]
    rw [← Category.assoc, CartesianMonoidalCategory.braiding_inv_snd, R.map_comp,
      Category.assoc, hNaturality,
      ← reassoc_of% (coherentNerveRealizationProjectionIso_hom_app_fst K X)]
  dsimp only [w]
  rw [coherentRealizationSimplicialHomMap_parameter, Equiv.symm_apply_apply, uncurry_curry]
  simp only [Category.assoc]
  change (β_ K (R.obj X)).inv ≫ P.inv.app X ≫
    R.map ((β_ X (verticallyDiscrete.obj K)).inv) ≫ R.map p ≫ e.hom.app Δ[2] = _
  rw [hParameter, Iso.inv_hom_id_app_assoc, CartesianMonoidalCategory.braiding_inv_fst_assoc]

end LeanFormalizations.CompleteSegalSpaces
