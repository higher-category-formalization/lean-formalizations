module

public import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationProjection

/-!
# The action of coherent nerve on simplicial mapping spaces

Taking the zero row of the internal hom of simplicial spaces gives their
simplicial mapping space. The coherent nerve acts on these mapping spaces
through its Cartesian exponential comparison. We identify the action on
families using the vertically discrete weight, as in the proof of
Riehl–Verity, *Elements of ∞-Category Theory*, Proposition E.2.2(ii).
The realization mapping-space comparison identifies this action with
precomposition by the counit, giving a retraction on each hom object.
-/

public section

open CategoryTheory Functor MonoidalCategory MonoidalClosed
open Limits (PreservesLimits)
open CartesianMonoidalCategory (fst snd lift prodComparison terminalComparison)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

local instance : PreservesLimits coherentNerve.{u} :=
  coherentNerveAdjunction.rightAdjoint_preservesLimits

local instance : PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

/-- The canonical action of coherent nerve on the simplicial hom from `A` to
`B`, with the target given by the zero row of the actual internal hom. -/
@[expose]
noncomputable def coherentNerveSimplicialHomMap (A B : SSet.{u}) :
    (ihom A).obj B ⟶ rowZero.obj ((ihom (coherentNerve.obj A)).obj (coherentNerve.obj B)) :=
  (coherentNerveCompRowZeroIso.inv.app ((ihom A).obj B)) ≫
    rowZero.map ((expComparison coherentNerve A).app B)

private noncomputable abbrev nerveWeight (K : SSet.{u}) :
    verticallyDiscrete.obj K ⟶ coherentNerve.obj K :=
  coherentNerveAdjunction.homEquiv _ _ (verticallyDiscreteRealizationIso.hom.app K)

private noncomputable def nerveParameterInput (A K : SSet.{u}) :
    coherentNerve.obj A ⊗ verticallyDiscrete.obj K ⟶ coherentNerve.obj (A ⊗ K) :=
  coherentNerve.obj A ◁ nerveWeight K ≫ inv (prodComparison coherentNerve A K)

private theorem nerveParameterInput_fst (A K : SSet.{u}) :
    nerveParameterInput A K ≫ coherentNerve.map (fst A K) =
      fst (coherentNerve.obj A) (verticallyDiscrete.obj K) := by
  dsimp only [nerveParameterInput]
  rw [Category.assoc, CartesianMonoidalCategory.inv_prodComparison_map_fst,
    CartesianMonoidalCategory.whiskerLeft_fst]

private theorem nerveParameterInput_snd (A K : SSet.{u}) :
    nerveParameterInput A K ≫ coherentNerve.map (snd A K) =
      snd (coherentNerve.obj A) (verticallyDiscrete.obj K) ≫ nerveWeight K := by
  dsimp only [nerveParameterInput]
  rw [Category.assoc, CartesianMonoidalCategory.inv_prodComparison_map_snd,
    CartesianMonoidalCategory.whiskerLeft_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem nerveParameterInput_counit (A K : SSet.{u}) :
    coherentNerveRealization.map (nerveParameterInput A K) ≫
        coherentNerveAdjunction.counit.app (A ⊗ K) =
      coherentNerveRealization.map ((β_ (coherentNerve.obj A) (verticallyDiscrete.obj K)).hom) ≫
        (coherentNerveRealizationProjectionIso K).hom.app (coherentNerve.obj A) ≫
        (β_ K (coherentNerveRealization.obj (coherentNerve.obj A))).hom ≫
        coherentNerveAdjunction.counit.app A ▷ K := by
  let N := coherentNerve.{u}
  let R := coherentNerveRealization.{u}
  let a := coherentNerveAdjunction.{u}
  let dK := verticallyDiscrete.obj K
  let ρ := verticallyDiscreteRealizationIso.hom.app K
  have hFst : R.map (N.map (fst A K)) ≫ a.counit.app A =
      a.counit.app (A ⊗ K) ≫ fst A K := a.counit.naturality (fst A K)
  have hSnd : R.map (N.map (snd A K)) ≫ a.counit.app K =
      a.counit.app (A ⊗ K) ≫ snd A K := a.counit.naturality (snd A K)
  have hWeight : R.map (nerveWeight K) ≫ a.counit.app K = ρ :=
    (a.homEquiv _ _).symm_apply_apply _
  have hFirst : R.map (nerveParameterInput A K) ≫ a.counit.app (A ⊗ K) ≫ fst A K =
      R.map (fst (N.obj A) dK) ≫ a.counit.app A := by
    rw [← hFst, ← R.map_comp_assoc, nerveParameterInput_fst]
  have hSecond : R.map (nerveParameterInput A K) ≫ a.counit.app (A ⊗ K) ≫ snd A K =
      R.map (snd (N.obj A) dK) ≫ ρ := by
    rw [← hSnd, ← R.map_comp_assoc, nerveParameterInput_snd, R.map_comp, Category.assoc, hWeight]
  apply CartesianMonoidalCategory.hom_ext
  · change (R.map (nerveParameterInput A K) ≫ a.counit.app (A ⊗ K)) ≫ fst A K =
      (R.map ((β_ (N.obj A) dK).hom) ≫ (coherentNerveRealizationProjectionIso K).hom.app (N.obj A) ≫
        (β_ K (R.obj (N.obj A))).hom ≫ a.counit.app A ▷ K) ≫ fst A K
    have hWhisker : (a.counit.app A ▷ K) ≫ fst A K =
        fst (R.obj (N.obj A)) K ≫ a.counit.app A :=
      CartesianMonoidalCategory.whiskerRight_fst (a.counit.app A) K
    simp only [Category.assoc]
    rw [hFirst, hWhisker, CartesianMonoidalCategory.braiding_hom_fst_assoc,
      reassoc_of% (coherentNerveRealizationProjectionIso_hom_app_snd K (N.obj A)),
      ← R.map_comp_assoc, CartesianMonoidalCategory.braiding_hom_snd]
  · change (R.map (nerveParameterInput A K) ≫ a.counit.app (A ⊗ K)) ≫ snd A K =
      (R.map ((β_ (N.obj A) dK).hom) ≫ (coherentNerveRealizationProjectionIso K).hom.app (N.obj A) ≫
        (β_ K (R.obj (N.obj A))).hom ≫ a.counit.app A ▷ K) ≫ snd A K
    have hWhisker : (a.counit.app A ▷ K) ≫ snd A K = snd (R.obj (N.obj A)) K :=
      CartesianMonoidalCategory.whiskerRight_snd (a.counit.app A) K
    simp only [Category.assoc]
    rw [hSecond, hWhisker, CartesianMonoidalCategory.braiding_hom_snd,
      coherentNerveRealizationProjectionIso_hom_app_fst]
    change R.map (snd (N.obj A) dK) ≫ ρ =
      R.map ((β_ (N.obj A) dK).hom) ≫ R.map (fst dK (N.obj A)) ≫ ρ
    rw [← R.map_comp_assoc, CartesianMonoidalCategory.braiding_hom_fst]

set_option backward.isDefEq.respectTransparency false in
/-- Transposing the action on a `K`-parameterized map applies the nerve to
the actual family of maps after inserting the vertically discrete weight. -/
theorem coherentNerveSimplicialHomMap_parameter {A B K : SSet.{u}}
    (f : K ⟶ (ihom A).obj B) :
    f ≫ coherentNerveSimplicialHomMap A B =
      verticallyDiscreteAdjRowZero.homEquiv K _
        (curry (coherentNerve.obj A ◁
            coherentNerveAdjunction.homEquiv _ _ (verticallyDiscreteRealizationIso.hom.app K) ≫
          inv (prodComparison coherentNerve A K) ≫ coherentNerve.map (uncurry f))) := by
  let H := (ihom A).obj B
  let a := verticallyDiscreteAdjRowZero.{u}
  let e := coherentNerveCompRowZeroIso.{u}
  let x := (expComparison coherentNerve A).app B
  have hWeight : a.homEquiv K (coherentNerve.obj K) (nerveWeight K) = e.inv.app K :=
    verticallyDiscreteRealizationIso_hom_mate_comp K
  have hNaturality :
      f ≫ e.inv.app H = e.inv.app K ≫ rowZero.map (coherentNerve.map f) :=
    e.inv.naturality f
  change f ≫ e.inv.app H ≫ rowZero.map x =
    a.homEquiv K _ (curry (nerveParameterInput A K ≫ coherentNerve.map (uncurry f)))
  rw [← Category.assoc, hNaturality, Category.assoc, ← hWeight, ← rowZero.map_comp,
    ← a.homEquiv_naturality_right]
  apply congrArg (a.homEquiv K _)
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, uncurry_expComparison]
  change coherentNerve.obj A ◁ nerveWeight K ≫
      coherentNerve.obj A ◁ coherentNerve.map f ≫ inv (prodComparison coherentNerve A H) ≫
        coherentNerve.map ((ihom.ev A).app B) =
    (coherentNerve.obj A ◁ nerveWeight K ≫ inv (prodComparison coherentNerve A K)) ≫
      coherentNerve.map (uncurry f)
  rw [← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← coherentNerve.map_comp, ← uncurry_eq, Category.assoc]

/-- Uncurrying the composite of two internal-hom families passes the first
output and the common parameter to the second family. -/
theorem uncurry_lift_comp {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] {A B D K : C} (f : K ⟶ (ihom A).obj B) (g : K ⟶ (ihom B).obj D) :
    uncurry (lift f g ≫ MonoidalClosed.comp A B D) =
      lift (uncurry f) (snd A K) ≫ uncurry g := by
  have hFirst : A ◁ f = lift (fst A K) (snd A K ≫ f) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hAssoc :
      (A ◁ lift f g) ≫ (α_ A ((ihom A).obj B) ((ihom B).obj D)).inv =
        lift (A ◁ f) (snd A K ≫ g) := by
    apply (cancel_mono (α_ A ((ihom A).obj B) ((ihom B).obj D)).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, hFirst,
      CartesianMonoidalCategory.lift_lift_associator_hom]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [CartesianMonoidalCategory.comp_lift]
  rw [uncurry_natural_left, MonoidalClosed.comp_eq, uncurry_curry, MonoidalClosed.compTranspose_eq]
  simp only [← Category.assoc, hAssoc, CartesianMonoidalCategory.lift_whiskerRight, uncurry_eq,
    CartesianMonoidalCategory.lift_whiskerLeft]

set_option backward.isDefEq.respectTransparency false in
private theorem nerveParameterInput_pair {A B K : SSet.{u}} (f : A ⊗ K ⟶ B) :
    nerveParameterInput A K ≫ coherentNerve.map (lift f (snd A K)) =
      lift (nerveParameterInput A K ≫ coherentNerve.map f)
        (snd (coherentNerve.obj A) (verticallyDiscrete.obj K)) ≫ nerveParameterInput B K := by
  have hFst : coherentNerve.map (lift f (snd A K)) ≫ coherentNerve.map (fst B K) =
      coherentNerve.map f := by
    rw [← coherentNerve.map_comp, CartesianMonoidalCategory.lift_fst]
  have hSnd : coherentNerve.map (lift f (snd A K)) ≫ coherentNerve.map (snd B K) =
      coherentNerve.map (snd A K) := by
    rw [← coherentNerve.map_comp, CartesianMonoidalCategory.lift_snd]
  apply (cancel_mono (prodComparison coherentNerve B K)).1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, hFst]
    rw [nerveParameterInput_fst, CartesianMonoidalCategory.lift_fst]
  · simp only [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, hSnd]
    rw [nerveParameterInput_snd, nerveParameterInput_snd, CartesianMonoidalCategory.lift_snd_assoc]

/-- The zero-row adjunct of a pair is the pair of the adjuncts followed by
the inverse of the zero-row product comparison. -/
theorem rowZero_homEquiv_lift {K : SSet.{u}} {X Y : SimplicialObject SSet.{u}}
    (f : verticallyDiscrete.obj K ⟶ X) (g : verticallyDiscrete.obj K ⟶ Y) :
    verticallyDiscreteAdjRowZero.homEquiv K (X ⊗ Y) (lift f g) =
      lift (verticallyDiscreteAdjRowZero.homEquiv K X f)
        (verticallyDiscreteAdjRowZero.homEquiv K Y g) ≫ inv (prodComparison rowZero X Y) := by
  let a := verticallyDiscreteAdjRowZero.{u}
  apply (cancel_mono (prodComparison rowZero X Y)).1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst,
      ← a.homEquiv_naturality_right, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd,
      ← a.homEquiv_naturality_right, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- The coherent nerve action preserves actual simplicial mapping-space
composition. The two families of maps have the same parameter. -/
theorem coherentNerveSimplicialHomMap_comp (A B D : SSet.{u}) :
    MonoidalClosed.comp A B D ≫ coherentNerveSimplicialHomMap A D =
      (coherentNerveSimplicialHomMap A B ⊗ₘ coherentNerveSimplicialHomMap B D) ≫
        inv (prodComparison rowZero ((ihom (coherentNerve.obj A)).obj (coherentNerve.obj B))
          ((ihom (coherentNerve.obj B)).obj (coherentNerve.obj D))) ≫
        rowZero.map (MonoidalClosed.comp (coherentNerve.obj A) (coherentNerve.obj B)
          (coherentNerve.obj D)) := by
  let N := coherentNerve.{u}
  let a := verticallyDiscreteAdjRowZero.{u}
  let H := (ihom A).obj B
  let J := (ihom B).obj D
  let K := H ⊗ J
  let f : K ⟶ H := fst H J
  let g : K ⟶ J := snd H J
  let v := curry (nerveParameterInput A K ≫ N.map (uncurry f))
  let w := curry (nerveParameterInput B K ≫ N.map (uncurry g))
  let c := MonoidalClosed.comp (N.obj A) (N.obj B) (N.obj D)
  have hFG : lift f g = 𝟙 K := CartesianMonoidalCategory.lift_fst_snd
  have hComp : uncurry (MonoidalClosed.comp A B D) =
      lift (uncurry f) (snd A K) ≫ uncurry g := by
    simpa only [hFG, Category.id_comp] using uncurry_lift_comp f g
  have hFamily : curry (nerveParameterInput A K ≫ N.map (uncurry (MonoidalClosed.comp A B D))) =
      lift v w ≫ c := by
    apply MonoidalClosed.uncurry_injective
    change uncurry (curry _) = uncurry (lift (curry _) (curry _) ≫ MonoidalClosed.comp _ _ _)
    rw [uncurry_curry, uncurry_lift_comp, uncurry_curry, uncurry_curry, hComp, N.map_comp,
      ← Category.assoc, nerveParameterInput_pair, Category.assoc]
  have hf : a.homEquiv K _ v = f ≫ coherentNerveSimplicialHomMap A B :=
    (coherentNerveSimplicialHomMap_parameter f).symm
  have hg : a.homEquiv K _ w = g ≫ coherentNerveSimplicialHomMap B D :=
    (coherentNerveSimplicialHomMap_parameter g).symm
  calc
    _ = a.homEquiv K _ (curry (nerveParameterInput A K ≫ N.map
        (uncurry (MonoidalClosed.comp A B D)))) := coherentNerveSimplicialHomMap_parameter _
    _ = a.homEquiv K _ (lift v w) ≫ rowZero.map c :=
      (congrArg (a.homEquiv K _) hFamily).trans (a.homEquiv_naturality_right _ _)
    _ = _ := by
      rw [rowZero_homEquiv_lift, hf, hg, Category.assoc]
      exact congrArg (fun h => h ≫ _)
        (CartesianMonoidalCategory.lift_fst_comp_snd_comp _ _)

set_option backward.isDefEq.respectTransparency false in
/-- On vertices, the simplicial hom action is the ordinary action of
coherent nerve. In particular, the standard internal-hom identity is carried
to the target identity, using the inverse terminal comparison of the zero row. -/
theorem coherentNerveSimplicialHomMap_curry' {A B : SSet.{u}} (f : A ⟶ B) :
    curry' f ≫ coherentNerveSimplicialHomMap A B =
      inv (terminalComparison rowZero) ≫ rowZero.map (curry' (coherentNerve.map f)) := by
  let N := coherentNerve.{u}
  let a := verticallyDiscreteAdjRowZero.{u}
  let K := 𝟙_ SSet.{u}
  let z := CartesianMonoidalCategory.toUnit (verticallyDiscrete.obj K)
  have hTerminal : a.homEquiv K _ z = inv (terminalComparison rowZero) := by
    apply (cancel_mono (terminalComparison rowZero)).1
    rw [IsIso.inv_hom_id]
    exact CartesianMonoidalCategory.toUnit_unique _ _
  have hFamily : curry (nerveParameterInput A K ≫ N.map (uncurry (curry' f))) =
      z ≫ curry' (N.map f) := by
    apply MonoidalClosed.uncurry_injective
    change uncurry (curry _) = uncurry (z ≫ curry ((ρ_ (N.obj A)).hom ≫ N.map f))
    rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
    change nerveParameterInput A K ≫ N.map (uncurry (curry ((ρ_ A).hom ≫ f))) =
      N.obj A ◁ z ≫ (ρ_ (N.obj A)).hom ≫ N.map f
    rw [uncurry_curry, N.map_comp, CartesianMonoidalCategory.rightUnitor_hom,
      CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom_assoc,
      ← Category.assoc]
    exact congrArg (· ≫ N.map f) (nerveParameterInput_fst A K)
  calc
    _ = a.homEquiv K _ (curry (nerveParameterInput A K ≫ N.map (uncurry (curry' f)))) :=
      coherentNerveSimplicialHomMap_parameter _
    _ = a.homEquiv K _ z ≫ rowZero.map (curry' (N.map f)) :=
      (congrArg (a.homEquiv K _) hFamily).trans (a.homEquiv_naturality_right _ _)
    _ = _ := by rw [hTerminal]

set_option backward.isDefEq.respectTransparency false in
/-- Under the original mapping-space comparison, the coherent nerve hom action
is precomposition with the actual realization–nerve counit. -/
theorem coherentNerveSimplicialHomMap_comp_mappingSpaceIso (A B : SSet.{u}) :
    coherentNerveSimplicialHomMap A B ≫
        (coherentNerveMappingSpaceIso (coherentNerve.obj A)).hom.app B =
      (pre (coherentNerveAdjunction.counit.app A)).app B := by
  let N := coherentNerve.{u}
  let R := coherentNerveRealization.{u}
  let a := coherentNerveAdjunction.{u}
  let v := verticallyDiscreteAdjRowZero.{u}
  let H := (ihom A).obj B
  let X := N.obj A
  let p := nerveParameterInput A H
  let q := R.mapIso (β_ X (verticallyDiscrete.obj H)) ≪≫
      (coherentNerveRealizationProjectionIso H).app X ≪≫ (β_ H (R.obj X))
  let ev : A ⊗ H ⟶ B := (ihom.ev A).app B
  have hAction : v.homEquiv H ((ihom X).obj (N.obj B)) (curry (p ≫ N.map ev)) =
      coherentNerveSimplicialHomMap A B := by
    have h := coherentNerveSimplicialHomMap_parameter (A := A) (B := B) (K := H) (𝟙 H)
    have hEv : uncurry (𝟙 H) = ev := uncurry_id_eq_ev A B
    change (𝟙 H) ≫ coherentNerveSimplicialHomMap A B =
      v.homEquiv H ((ihom X).obj (N.obj B)) (curry (X ◁ nerveWeight H ≫
        inv (prodComparison N A H) ≫ N.map (uncurry (𝟙 H)))) at h
    rw [Category.id_comp, hEv] at h
    change v.homEquiv H ((ihom X).obj (N.obj B)) (curry
      ((X ◁ nerveWeight H ≫ inv (prodComparison N A H)) ≫ N.map ev)) = _
    rw [Category.assoc]
    exact h.symm
  have hTranspose :
      uncurry ((v.homEquiv H ((ihom X).obj (N.obj B))).symm
        (coherentNerveSimplicialHomMap A B)) = p ≫ N.map ev := by
    rw [← hAction, Equiv.symm_apply_apply, uncurry_curry]
  have hCounit : R.map (N.map ev) ≫ a.counit.app B = a.counit.app (A ⊗ H) ≫ ev :=
    a.counit.naturality ev
  have hMate : R.map p ≫ a.counit.app (A ⊗ H) = q.hom ≫ a.counit.app A ▷ H := by
    simp only [q, Iso.trans_hom, R.mapIso_hom, Category.assoc]
    change R.map p ≫ a.counit.app (A ⊗ H) =
      R.map ((β_ X (verticallyDiscrete.obj H)).hom) ≫
        (coherentNerveRealizationProjectionIso H).hom.app X ≫
        (β_ H (R.obj X)).hom ≫ a.counit.app A ▷ H
    exact nerveParameterInput_counit A H
  apply MonoidalClosed.uncurry_injective
  rw [coherentNerveMappingSpaceIso_hom_app_uncurry, hTranspose, uncurry_pre]
  change q.inv ≫ R.map (p ≫ N.map ev) ≫ a.counit.app B = a.counit.app A ▷ H ≫ ev
  rw [R.map_comp, Category.assoc, hCounit, ← Category.assoc (R.map p), hMate,
    Category.assoc, q.inv_hom_id_assoc]

/-- The retraction on simplicial hom objects obtained by precomposing the
realized family with the natural section of the counit. -/
noncomputable def coherentNerveSimplicialHomRetraction (A B : SSet.{u}) :
    rowZero.obj ((ihom (coherentNerve.obj A)).obj (coherentNerve.obj B)) ⟶ (ihom A).obj B :=
  (coherentNerveMappingSpaceIso (coherentNerve.obj A)).hom.app B ≫
    (pre (coherentNerveCounitSection.app A)).app B

/-- The retraction recovers each simplicial family from its coherent nerve. -/
theorem coherentNerveSimplicialHomMap_comp_retraction (A B : SSet.{u}) :
    coherentNerveSimplicialHomMap A B ≫ coherentNerveSimplicialHomRetraction A B = 𝟙 _ := by
  have hCounit : coherentNerveCounitSection.app A ≫ coherentNerveAdjunction.counit.app A = 𝟙 A :=
    congrArg (fun t => t.app A) coherentNerveCounitSection_comp_counit
  rw [coherentNerveSimplicialHomRetraction, ← Category.assoc,
    coherentNerveSimplicialHomMap_comp_mappingSpaceIso, ← NatTrans.comp_app, ← pre_map,
    hCounit]
  exact congrArg (fun t => t.app B) (pre_id A)

example (A : SSet.{u}) :
    MonoidalClosed.id A ≫ coherentNerveSimplicialHomMap A A =
      inv (terminalComparison rowZero) ≫ rowZero.map (MonoidalClosed.id (coherentNerve.obj A)) := by
  simpa only [coherentNerve.map_id, curry'_id] using
    coherentNerveSimplicialHomMap_curry' (𝟙 A)

-- Two composable families share a walking-arrow parameter. The second family
-- records both the output of the first family and the parameter itself.
example :
    let A := (Δ[0] : SSet.{u})
    let K := (Δ[1] : SSet.{u})
    let C := K ⊗ K
    let f : K ⟶ (ihom A).obj K := curry (snd A K)
    let g : K ⟶ (ihom K).obj C := curry (𝟙 C)
    uncurry (lift f g ≫ MonoidalClosed.comp A K C) = lift (snd A K) (snd A K) ∧
      lift f g ≫ MonoidalClosed.comp A K C ≫ coherentNerveSimplicialHomMap A C =
        lift (f ≫ coherentNerveSimplicialHomMap A K)
          (g ≫ coherentNerveSimplicialHomMap K C) ≫
          inv (prodComparison rowZero ((ihom (coherentNerve.obj A)).obj (coherentNerve.obj K))
            ((ihom (coherentNerve.obj K)).obj (coherentNerve.obj C))) ≫
          rowZero.map (MonoidalClosed.comp (coherentNerve.obj A) (coherentNerve.obj K)
            (coherentNerve.obj C)) := by
  intro A K C f g
  constructor
  · rw [uncurry_lift_comp]
    simp only [f, g, uncurry_curry]
    exact Category.comp_id _
  · rw [coherentNerveSimplicialHomMap_comp, CartesianMonoidalCategory.lift_map_assoc]

-- A family depending on both walking-arrow coordinates survives the round trip.
example :
    let A := (Δ[1] : SSet.{u})
    let K := (Δ[1] : SSet.{u})
    uncurry (curry ((β_ A K).hom) ≫ coherentNerveSimplicialHomMap A (K ⊗ A) ≫
      coherentNerveSimplicialHomRetraction A (K ⊗ A)) = (β_ A K).hom := by
  intro A K
  rw [coherentNerveSimplicialHomMap_comp_retraction, Category.comp_id, uncurry_curry]

end LeanFormalizations.CompleteSegalSpaces
