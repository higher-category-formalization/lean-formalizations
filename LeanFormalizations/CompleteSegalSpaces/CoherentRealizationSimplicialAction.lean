module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveSimplicialAction

/-!
# The action of coherent realization on simplicial mapping spaces

The ambient realization–nerve adjunction induces the action of realization
by applying its unit inside the mapping-space comparison. Uncurrying gives
the realized parameterized family through the realization tensor comparison,
as in Riehl–Verity, *Elements of ∞-Category Theory*, A.4.6 and E.2.2(ii).
The unit and counit express both directions of the original comparison
through the simplicial hom actions. The comparison is enriched natural in
both the source and the target.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Limits (PreservesLimits)
open CartesianMonoidalCategory (fst snd lift prodComparison terminalComparison)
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

set_option backward.isDefEq.respectTransparency false in
/-- The forward mapping-space comparison applies realization to a family
and postcomposes with the actual realization–nerve counit. -/
theorem coherentRealizationSimplicialHomMap_comp_counit
    (X : SimplicialObject SSet.{u}) (B : SSet.{u}) :
    coherentRealizationSimplicialHomMap X (coherentNerve.obj B) ≫
        (ihom (coherentNerveRealization.obj X)).map (coherentNerveAdjunction.counit.app B) =
      (coherentNerveMappingSpaceIso X).hom.app B := by
  let R := coherentNerveRealization.{u}
  let N := coherentNerve.{u}
  let a := coherentNerveAdjunction.{u}
  let e := coherentNerveMappingSpaceIso X
  let η : N.obj B ⟶ N.obj (R.obj (N.obj B)) := a.unit.app (N.obj B)
  let ε : R.obj (N.obj B) ⟶ B := a.counit.app B
  have hNatural : rowZero.map ((ihom X).map (N.map ε)) ≫ e.hom.app B =
      e.hom.app (R.obj (N.obj B)) ≫ (ihom (R.obj X)).map ε :=
    e.hom.naturality ε
  have hTriangle : η ≫ N.map ε = 𝟙 (N.obj B) := a.right_triangle_components B
  have hIdentity : rowZero.map ((ihom X).map (𝟙 (N.obj B))) =
      𝟙 (rowZero.obj ((ihom X).obj (N.obj B))) := by
    rw [(ihom X).map_id, rowZero.map_id]
  change (rowZero.map ((ihom X).map η) ≫ e.hom.app (R.obj (N.obj B))) ≫
    (ihom (R.obj X)).map ε = e.hom.app B
  rw [Category.assoc, ← hNatural, ← rowZero.map_comp_assoc, ← (ihom X).map_comp, hTriangle]
  rw [hIdentity, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse mapping-space comparison applies the coherent nerve to a
family and precomposes with the actual realization–nerve unit. -/
theorem coherentNerveMappingSpaceIso_inv_app_eq_unit
    (X : SimplicialObject SSet.{u}) (B : SSet.{u}) :
    (coherentNerveMappingSpaceIso X).inv.app B =
      coherentNerveSimplicialHomMap (coherentNerveRealization.obj X) B ≫
        rowZero.map ((pre (coherentNerveAdjunction.unit.app X)).app (coherentNerve.obj B)) := by
  let R := coherentNerveRealization.{u}
  let N := coherentNerve.{u}
  let a := coherentNerveAdjunction.{u}
  let e := coherentNerveMappingSpaceIso X
  let η : X ⟶ N.obj (R.obj X) := a.unit.app X
  have hNatural := congrArg (fun t => t.app B) (coherentNerveMappingSpaceIso_natural_source η)
  change rowZero.map ((pre η).app (N.obj B)) ≫ e.hom.app B =
    (coherentNerveMappingSpaceIso (N.obj (R.obj X))).hom.app B ≫ (pre (R.map η)).app B at hNatural
  have hTriangle : R.map η ≫ a.counit.app (R.obj X) = 𝟙 (R.obj X) := a.left_triangle_components X
  apply (cancel_mono (e.hom.app B)).1
  change e.inv.app B ≫ e.hom.app B =
    (coherentNerveSimplicialHomMap (R.obj X) B ≫ rowZero.map ((pre η).app (N.obj B))) ≫ e.hom.app B
  rw [Iso.inv_hom_id_app, Category.assoc, hNatural, ← Category.assoc,
    coherentNerveSimplicialHomMap_comp_mappingSpaceIso, ← NatTrans.comp_app, ← pre_map, hTriangle]
  exact (congrArg (fun t => t.app B) (pre_id (R.obj X))).symm

local instance : PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

private noncomputable def realizationHomTensorIso (X : SimplicialObject SSet.{u}) (K : SSet.{u}) :
    coherentNerveRealization.obj (X ⊗ verticallyDiscrete.obj K) ≅
      coherentNerveRealization.obj X ⊗ K :=
  coherentNerveRealization.mapIso (β_ X (verticallyDiscrete.obj K)) ≪≫
    (coherentNerveRealizationProjectionIso K).app X ≪≫ (β_ K (coherentNerveRealization.obj X))

private theorem realizationHomTensorIso_hom_fst (X : SimplicialObject SSet.{u}) (K : SSet.{u}) :
    (realizationHomTensorIso X K).hom ≫ fst (coherentNerveRealization.obj X) K =
      coherentNerveRealization.map (fst X (verticallyDiscrete.obj K)) := by
  let R := coherentNerveRealization.{u}
  let dK := verticallyDiscrete.obj K
  simp only [realizationHomTensorIso, Iso.trans_hom, Category.assoc]
  change R.map ((β_ X dK).hom) ≫ (coherentNerveRealizationProjectionIso K).hom.app X ≫
    (β_ K (R.obj X)).hom ≫ fst (R.obj X) K = _
  rw [CartesianMonoidalCategory.braiding_hom_fst, coherentNerveRealizationProjectionIso_hom_app_snd,
    ← R.map_comp, CartesianMonoidalCategory.braiding_hom_snd]

private theorem realizationHomTensorIso_hom_snd (X : SimplicialObject SSet.{u}) (K : SSet.{u}) :
    (realizationHomTensorIso X K).hom ≫ snd (coherentNerveRealization.obj X) K =
      coherentNerveRealization.map (snd X (verticallyDiscrete.obj K)) ≫
        verticallyDiscreteRealizationIso.hom.app K := by
  let R := coherentNerveRealization.{u}
  let dK := verticallyDiscrete.obj K
  simp only [realizationHomTensorIso, Iso.trans_hom, Category.assoc]
  change R.map ((β_ X dK).hom) ≫ (coherentNerveRealizationProjectionIso K).hom.app X ≫
    (β_ K (R.obj X)).hom ≫ snd (R.obj X) K = _
  rw [CartesianMonoidalCategory.braiding_hom_snd, coherentNerveRealizationProjectionIso_hom_app_fst,
    ← R.map_comp_assoc, CartesianMonoidalCategory.braiding_hom_fst]

private theorem realizationHomTensorIso_inv_pair {X Y : SimplicialObject SSet.{u}}
    {K : SSet.{u}} (f : X ⊗ verticallyDiscrete.obj K ⟶ Y) :
    (realizationHomTensorIso X K).inv ≫
        coherentNerveRealization.map (lift f (snd X (verticallyDiscrete.obj K))) =
      lift ((realizationHomTensorIso X K).inv ≫ coherentNerveRealization.map f)
        (snd (coherentNerveRealization.obj X) K) ≫ (realizationHomTensorIso Y K).inv := by
  let R := coherentNerveRealization.{u}
  let e := realizationHomTensorIso X K
  let e' := realizationHomTensorIso Y K
  change e.inv ≫ R.map (lift f (snd X (verticallyDiscrete.obj K))) =
    lift (e.inv ≫ R.map f) (snd (R.obj X) K) ≫ e'.inv
  apply (cancel_mono e'.hom).1
  simp only [Category.assoc, e'.inv_hom_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc]
    change e.inv ≫ R.map (lift f (snd X (verticallyDiscrete.obj K))) ≫ e'.hom ≫
      fst (R.obj Y) K = _
    rw [realizationHomTensorIso_hom_fst, ← R.map_comp, CartesianMonoidalCategory.lift_fst]
    exact ((congrArg (lift (e.inv ≫ R.map f) (snd (R.obj X) K) ≫ ·)
      (Category.id_comp (fst (R.obj Y) K))).trans (CartesianMonoidalCategory.lift_fst _ _)).symm
  · simp only [Category.assoc]
    change e.inv ≫ R.map (lift f (snd X (verticallyDiscrete.obj K))) ≫ e'.hom ≫
      snd (R.obj Y) K = _
    rw [realizationHomTensorIso_hom_snd, ← R.map_comp_assoc, CartesianMonoidalCategory.lift_snd,
      ← realizationHomTensorIso_hom_snd, e.inv_hom_id_assoc, Category.id_comp,
      CartesianMonoidalCategory.lift_snd]

private theorem coherentRealizationSimplicialHomMap_parameter_iso
    {X Y : SimplicialObject SSet.{u}} {K : SSet.{u}} (w : K ⟶ rowZero.obj ((ihom X).obj Y)) :
    uncurry (w ≫ coherentRealizationSimplicialHomMap X Y) =
      (realizationHomTensorIso X K).inv ≫ coherentNerveRealization.map
        (uncurry ((verticallyDiscreteAdjRowZero.homEquiv K ((ihom X).obj Y)).symm w)) := by
  rw [coherentRealizationSimplicialHomMap_parameter]
  simp only [realizationHomTensorIso, Iso.trans_inv, coherentNerveRealization.mapIso_inv, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The realization action preserves internal-hom composition with one common
simplicial parameter for the two families of maps. -/
theorem coherentRealizationSimplicialHomMap_comp (X Y Z : SimplicialObject SSet.{u}) :
    inv (prodComparison rowZero ((ihom X).obj Y) ((ihom Y).obj Z)) ≫
        rowZero.map (MonoidalClosed.comp X Y Z) ≫ coherentRealizationSimplicialHomMap X Z =
      (coherentRealizationSimplicialHomMap X Y ⊗ₘ coherentRealizationSimplicialHomMap Y Z) ≫
        MonoidalClosed.comp (coherentNerveRealization.obj X) (coherentNerveRealization.obj Y)
          (coherentNerveRealization.obj Z) := by
  let R := coherentNerveRealization.{u}
  let v := verticallyDiscreteAdjRowZero.{u}
  let H := (ihom X).obj Y
  let J := (ihom Y).obj Z
  let K := rowZero.obj H ⊗ rowZero.obj J
  let f := (v.homEquiv K H).symm (fst (rowZero.obj H) (rowZero.obj J))
  let g := (v.homEquiv K J).symm (snd (rowZero.obj H) (rowZero.obj J))
  let p := inv (prodComparison rowZero H J)
  let c := MonoidalClosed.comp X Y Z
  have hLift : v.homEquiv K (H ⊗ J) (lift f g) = p := by
    rw [rowZero_homEquiv_lift]
    change lift (v.homEquiv K H f) (v.homEquiv K J g) ≫ p = p
    dsimp only [f, g]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
  have hFamily : (v.homEquiv K ((ihom X).obj Z)).symm (p ≫ rowZero.map c) = lift f g ≫ c := by
    rw [← hLift, ← v.homEquiv_naturality_right, Equiv.symm_apply_apply]
  have hf :
      uncurry (fst (rowZero.obj H) (rowZero.obj J) ≫ coherentRealizationSimplicialHomMap X Y) =
        (realizationHomTensorIso X K).inv ≫ R.map (uncurry f) :=
    coherentRealizationSimplicialHomMap_parameter_iso _
  have hg :
      uncurry (snd (rowZero.obj H) (rowZero.obj J) ≫ coherentRealizationSimplicialHomMap Y Z) =
        (realizationHomTensorIso Y K).inv ≫ R.map (uncurry g) :=
    coherentRealizationSimplicialHomMap_parameter_iso _
  apply MonoidalClosed.uncurry_injective
  rw [← Category.assoc]
  change uncurry ((p ≫ rowZero.map c) ≫ coherentRealizationSimplicialHomMap X Z) = _
  rw [coherentRealizationSimplicialHomMap_parameter_iso, hFamily]
  change (realizationHomTensorIso X K).inv ≫ R.map (uncurry (lift f g ≫ MonoidalClosed.comp X Y Z)) = _
  rw [uncurry_lift_comp, R.map_comp, ← Category.assoc, realizationHomTensorIso_inv_pair, Category.assoc,
    ← CartesianMonoidalCategory.lift_fst_comp_snd_comp (coherentRealizationSimplicialHomMap X Y)
      (coherentRealizationSimplicialHomMap Y Z), uncurry_lift_comp, hf, hg]

set_option backward.isDefEq.respectTransparency false in
/-- On ordinary maps, the simplicial hom action agrees with realization. -/
theorem coherentRealizationSimplicialHomMap_curry' {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) :
    inv (terminalComparison rowZero) ≫ rowZero.map (curry' f) ≫
      coherentRealizationSimplicialHomMap X Y = curry' (coherentNerveRealization.map f) := by
  let R := coherentNerveRealization.{u}
  let v := verticallyDiscreteAdjRowZero.{u}
  let K := 𝟙_ SSet.{u}
  let z := CartesianMonoidalCategory.toUnit (verticallyDiscrete.obj K)
  let p := inv (terminalComparison rowZero)
  have hTerminal : v.homEquiv K _ z = p := by
    apply (cancel_mono (terminalComparison rowZero)).1
    change v.homEquiv K _ z ≫ terminalComparison rowZero = p ≫ terminalComparison rowZero
    rw [IsIso.inv_hom_id]
    exact CartesianMonoidalCategory.toUnit_unique _ _
  have hFamily : (v.homEquiv K ((ihom X).obj Y)).symm (p ≫ rowZero.map (curry' f)) =
      z ≫ curry' f := by
    rw [← hTerminal, ← v.homEquiv_naturality_right, Equiv.symm_apply_apply]
  have hUncurry : uncurry (z ≫ curry' f) = fst X (verticallyDiscrete.obj K) ≫ f := by
    rw [uncurry_natural_left]
    change X ◁ z ≫ uncurry (curry ((ρ_ X).hom ≫ f)) = _
    rw [uncurry_curry, CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom_assoc]
  apply MonoidalClosed.uncurry_injective
  rw [← Category.assoc]
  change uncurry ((p ≫ rowZero.map (curry' f)) ≫ coherentRealizationSimplicialHomMap X Y) =
    uncurry (curry ((ρ_ (R.obj X)).hom ≫ R.map f))
  rw [coherentRealizationSimplicialHomMap_parameter_iso, hFamily, hUncurry,
    uncurry_curry, R.map_comp, ← reassoc_of% (realizationHomTensorIso_hom_fst X K),
    Iso.inv_hom_id_assoc, CartesianMonoidalCategory.rightUnitor_hom]

private theorem ihomComp_post {C : Type*} [Category* C] [MonoidalCategory C]
    (X Y : C) [Closed X] [Closed Y] {A B : C} (f : A ⟶ B) :
    MonoidalClosed.comp X Y A ≫ (ihom X).map f =
      (ihom X).obj Y ◁ (ihom Y).map f ≫ MonoidalClosed.comp X Y B := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_left]
  simp only [comp_eq, uncurry_curry, compTranspose_eq, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  exact congrArg (fun t => _ ≫ _ ≫ t) ((ihom.ev Y).naturality f).symm

private theorem ihomComp_pre {C : Type*} [Category* C] [MonoidalCategory C]
    {X X' : C} (f : X' ⟶ X) (Y Z : C) [Closed X] [Closed X'] [Closed Y] :
    MonoidalClosed.comp X Y Z ≫ (pre f).app Z =
      (pre f).app Y ▷ (ihom Y).obj Z ≫ MonoidalClosed.comp X' Y Z := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_natural_left]
  simp only [comp_eq, uncurry_curry, compTranspose_eq]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    id_tensor_pre_app_comp_ev, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The forward ambient mapping-space comparison commutes with composition
by a simplicial family in the source. -/
theorem coherentNerveMappingSpaceIso_enriched_natural_source
    (X Y : SimplicialObject SSet.{u}) (B : SSet.{u}) :
    inv (prodComparison rowZero ((ihom X).obj Y) ((ihom Y).obj (coherentNerve.obj B))) ≫
        rowZero.map (MonoidalClosed.comp X Y (coherentNerve.obj B)) ≫
        (coherentNerveMappingSpaceIso X).hom.app B =
      (coherentRealizationSimplicialHomMap X Y ⊗ₘ (coherentNerveMappingSpaceIso Y).hom.app B) ≫
        MonoidalClosed.comp (coherentNerveRealization.obj X) (coherentNerveRealization.obj Y) B := by
  rw [← coherentRealizationSimplicialHomMap_comp_counit X B,
    ← Category.assoc, ← Category.assoc, Category.assoc
      (inv (prodComparison rowZero ((ihom X).obj Y) ((ihom Y).obj (coherentNerve.obj B)))),
    coherentRealizationSimplicialHomMap_comp, Category.assoc, ihomComp_post,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    coherentRealizationSimplicialHomMap_comp_counit]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse ambient mapping-space comparison commutes with composition
by a simplicial family in the target. -/
theorem coherentNerveMappingSpaceIso_inv_enriched_natural_target
    (X : SimplicialObject SSet.{u}) (A B : SSet.{u}) :
    ((coherentNerveMappingSpaceIso X).inv.app A ⊗ₘ coherentNerveSimplicialHomMap A B) ≫
        inv (prodComparison rowZero ((ihom X).obj (coherentNerve.obj A))
          ((ihom (coherentNerve.obj A)).obj (coherentNerve.obj B))) ≫
        rowZero.map (MonoidalClosed.comp X (coherentNerve.obj A) (coherentNerve.obj B)) =
      MonoidalClosed.comp (coherentNerveRealization.obj X) A B ≫
        (coherentNerveMappingSpaceIso X).inv.app B := by
  let N := coherentNerve.{u}
  let R := coherentNerveRealization.{u}
  rw [coherentNerveMappingSpaceIso_inv_app_eq_unit X B,
    ← Category.assoc (MonoidalClosed.comp (R.obj X) A B), coherentNerveSimplicialHomMap_comp]
  simp only [Category.assoc]
  rw [← rowZero.map_comp, ihomComp_pre, rowZero.map_comp, ← Category.assoc
      (inv (prodComparison rowZero ((ihom (N.obj (R.obj X))).obj (N.obj A))
        ((ihom (N.obj A)).obj (N.obj B)))),
    CartesianMonoidalCategory.prodComparison_inv_natural_whiskerRight,
    Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, ← coherentNerveMappingSpaceIso_inv_app_eq_unit]
  rfl

-- The first family selects the common walking-arrow parameter, and the second
-- records both its input and that same parameter. The transpose preserves the
-- resulting diagonal, whose two endpoints remain distinct.
example :
    let K := (Δ[1] : SSet.{u})
    let X := verticallyDiscrete.obj (Δ[0] : SSet.{u})
    let R := coherentNerveRealization.{u}
    let N := coherentNerve.{u}
    let B := K ⊗ K
    let f : K ⟶ (ihom (R.obj X)).obj K := curry (snd (R.obj X) K)
    let g : K ⟶ (ihom K).obj B := curry (𝟙 B)
    let e := coherentNerveMappingSpaceIso X
    let p := inv (prodComparison rowZero ((ihom X).obj (N.obj K)) ((ihom (N.obj K)).obj (N.obj B)))
    let c := rowZero.map (MonoidalClosed.comp X (N.obj K) (N.obj B))
    let v (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ K :=
      SSet.stdSimplex.map (SimplexCategory.const _ _ i)
    let endpoint (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ R.obj X ⊗ K :=
      lift (verticallyDiscreteRealizationIso.inv.app Δ[0]) (v i)
    let diagonal := lift (snd (R.obj X) K) (snd (R.obj X) K)
    uncurry ((lift (f ≫ e.inv.app K) (g ≫ coherentNerveSimplicialHomMap K B) ≫ p ≫ c) ≫
        e.hom.app B) = diagonal ∧
      endpoint 0 ≫ diagonal ≠ endpoint 1 ≫ diagonal := by
  intro K X R N B f g e p c v endpoint diagonal
  constructor
  · rw [← CartesianMonoidalCategory.lift_map_assoc]
    rw [show (e.inv.app K ⊗ₘ coherentNerveSimplicialHomMap K B) ≫ p ≫ c =
      MonoidalClosed.comp (R.obj X) K B ≫ e.inv.app B from
        coherentNerveMappingSpaceIso_inv_enriched_natural_target X K B]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    change uncurry (lift f g ≫ MonoidalClosed.comp (R.obj X) K B ≫
      𝟙 ((ihom (R.obj X)).obj B)) = _
    rw [Category.comp_id, uncurry_lift_comp]
    simp only [f, g, uncurry_curry]
    exact Category.comp_id _
  · intro h
    have hv := congrArg (· ≫ fst K K) h
    simp only [endpoint, diagonal, Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd] at hv
    have hs := SSet.stdSimplex.map_injective hv
    have hCoordinate := congrArg (fun k : ⦋0⦌ ⟶ ⦋1⦌ => k.toOrderHom (0 : Fin 1)) hs
    exact (by decide : (0 : Fin 2) ≠ 1) hCoordinate

example (X : SimplicialObject SSet.{u}) :
    inv (terminalComparison rowZero) ≫ rowZero.map (MonoidalClosed.id X) ≫
      coherentRealizationSimplicialHomMap X X = MonoidalClosed.id (coherentNerveRealization.obj X) := by
  simpa only [coherentNerveRealization.map_id, curry'_id] using
    coherentRealizationSimplicialHomMap_curry' (𝟙 X)

-- The first map selects the walking-arrow parameter. The second records its
-- input and the same parameter, so their composition records it twice.
example :
    let K := (Δ[1] : SSet.{u})
    let X := verticallyDiscrete.obj (Δ[0] : SSet.{u})
    let Y := verticallyDiscrete.obj K
    let Z := Y ⊗ Y
    let f : Y ⟶ (ihom X).obj Y := curry (snd X Y)
    let g : Y ⟶ (ihom Y).obj Z := curry (𝟙 Z)
    let f₀ := verticallyDiscreteAdjRowZero.homEquiv K _ f
    let g₀ := verticallyDiscreteAdjRowZero.homEquiv K _ g
    uncurry (lift f g ≫ MonoidalClosed.comp X Y Z) = lift (snd X Y) (snd X Y) ∧
      lift f₀ g₀ ≫ inv (prodComparison rowZero ((ihom X).obj Y) ((ihom Y).obj Z)) ≫
        rowZero.map (MonoidalClosed.comp X Y Z) ≫ coherentRealizationSimplicialHomMap X Z =
      lift (f₀ ≫ coherentRealizationSimplicialHomMap X Y) (g₀ ≫ coherentRealizationSimplicialHomMap Y Z) ≫
        MonoidalClosed.comp (coherentNerveRealization.obj X) (coherentNerveRealization.obj Y)
          (coherentNerveRealization.obj Z) := by
  intro K X Y Z f g f₀ g₀
  constructor
  · rw [uncurry_lift_comp]
    simp only [f, g, uncurry_curry]
    exact Category.comp_id _
  · rw [coherentRealizationSimplicialHomMap_comp, CartesianMonoidalCategory.lift_map_assoc]

-- Starting with a nonconstant family on the realized source, use the
-- nerve and unit transpose and then the realization and counit transpose.
example (X : SimplicialObject SSet.{u}) :
    let K := (Δ[1] : SSet.{u})
    let k := SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 3))
    let RX := coherentNerveRealization.obj X
    let w := curry (snd RX K ≫ k)
    uncurry (w ≫ coherentNerveSimplicialHomMap RX Δ[2] ≫
        rowZero.map ((pre (coherentNerveAdjunction.unit.app X)).app (coherentNerve.obj Δ[2])) ≫
        coherentRealizationSimplicialHomMap X (coherentNerve.obj Δ[2]) ≫
        (ihom RX).map (coherentNerveAdjunction.counit.app Δ[2])) = snd RX K ≫ k := by
  intro K k RX w
  rw [coherentRealizationSimplicialHomMap_comp_counit,
    ← Category.assoc (coherentNerveSimplicialHomMap RX Δ[2]),
    ← coherentNerveMappingSpaceIso_inv_app_eq_unit, Iso.inv_hom_id_app, Category.comp_id]
  exact uncurry_curry _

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
