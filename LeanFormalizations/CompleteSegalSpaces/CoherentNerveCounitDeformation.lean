module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveHomotopy
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveLocalEquivalenceCriterion
public import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationProjection

import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The coherent realization–nerve counit and local equivalence

For every simplicial set A the actual realization–nerve counit has a
strict section. Transport the homotopy of the adjunction unit through
the realization projection formula. This deforms the counit followed
by its section to the identity along the walking isomorphism.

By the precomposition argument of Riehl–Verity, *Elements of ∞-Category
Theory*, Corollary E.1.2, this proves the local condition of Definition
1.3.8(ii) for the coherent nerve in Proposition E.2.2(ii). The interval
is the one in Definition 1.1.23.
-/

public section

open CategoryTheory MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

-- On the vertically discrete recovery adjunct, the unit agrees with the
-- nerve of the existing section. Transpose again to compare zero rows.
set_option backward.isDefEq.respectTransparency false in
private theorem unitHomotopy_source (A : SSet.{u}) :
    verticallyDiscreteCylinderEndpoint (coherentNerve.obj A) SSet.coherentIso.x₀ ≫
      coherentNerveHomotopy (coherentNerveAdjunction.unit.app (coherentNerve.obj A)) =
        coherentNerve.map (coherentNerveCounitSection.app A) := by
  apply coherentNerveHomotopy_source
  let a := coherentNerveAdjunction.{u}
  let R := coherentNerveRealization.{u}
  let N := coherentNerve.{u}
  let D := verticallyDiscrete.{u}
  let e := verticallyDiscreteRealizationIso.{u}
  let s := coherentNerveCounitSection.app A
  let j := a.homEquiv (D.obj A) A (e.hom.app A)
  have h : j ≫ a.unit.app (N.obj A) = j ≫ N.map s := by
    rw [← a.homEquiv_id, ← a.homEquiv_naturality_left, Category.comp_id]
    unfold j
    rw [← a.homEquiv_naturality_right]
    unfold s
    rw [coherentNerveCounitSection_app, e.hom_inv_id_app_assoc]
    rfl
  let v := verticallyDiscreteAdjRowZero.{u}
  have hv := congrArg (v.homEquiv A (N.obj (R.obj (N.obj A)))) h
  rw [v.homEquiv_naturality_right, v.homEquiv_naturality_right,
    verticallyDiscreteRealizationIso_hom_mate_comp] at hv
  exact (cancel_epi (coherentNerveCompRowZeroIso.inv.app A)).1 hv

-- The two projections identify realization of an endpoint with insertion
-- of the same vertex into the cylinder of the realized object.
set_option backward.isDefEq.respectTransparency false in
private theorem realization_endpoint (X : SimplicialObject SSet.{u}) {K : SSet.{u}}
    (v : K _⦋0⦌) :
    coherentNerveRealization.map (verticallyDiscreteCylinderEndpoint X v) ≫
        (coherentNerveRealizationProjectionIso K).hom.app X =
      lift (𝟙 (coherentNerveRealization.obj X)) (SSet.const v) ≫
        (β_ K (coherentNerveRealization.obj X)).inv := by
  let R := coherentNerveRealization.{u}
  let e := verticallyDiscreteRealizationIso.{u}
  have h : R.map (verticallyDiscrete.map (SSet.const (X := Δ[0]) v)) ≫ e.hom.app K =
      e.hom.app Δ[0] ≫ SSet.const v :=
    e.hom.naturality (SSet.const (X := Δ[0]) v)
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, coherentNerveRealizationProjectionIso_hom_app_fst,
      ← coherentNerveRealization.map_comp_assoc, verticallyDiscreteCylinderEndpoint,
      CartesianMonoidalCategory.lift_fst, coherentNerveRealization.map_comp, Category.assoc, h,
      SSet.comp_const, SSet.comp_const, Category.assoc, CartesianMonoidalCategory.braiding_inv_fst,
      CartesianMonoidalCategory.lift_snd]
  · rw [Category.assoc, coherentNerveRealizationProjectionIso_hom_app_snd,
      ← coherentNerveRealization.map_comp, verticallyDiscreteCylinderEndpoint,
      CartesianMonoidalCategory.lift_snd, coherentNerveRealization.map_id, Category.assoc,
      CartesianMonoidalCategory.braiding_inv_snd, CartesianMonoidalCategory.lift_fst]

/-- The adjunct of the unit homotopy, with the interval placed on the
right of the realization by the projection isomorphism and symmetry. -/
@[expose]
noncomputable def coherentNerveCounitDeformation (A : SSet.{u}) :
    coherentNerveRealization.obj (coherentNerve.obj A) ⊗ SSet.coherentIso ⟶
      coherentNerveRealization.obj (coherentNerve.obj A) :=
  let X := coherentNerve.obj A
  let T := coherentNerveRealization.obj X
  (β_ SSet.coherentIso T).inv ≫
    (coherentNerveRealizationProjectionIso SSet.coherentIso).inv.app X ≫
      (coherentNerveAdjunction.homEquiv _ T).symm
        (coherentNerveHomotopy (coherentNerveAdjunction.unit.app X))

private theorem deformation_endpoint (A : SSet.{u}) (v : SSet.coherentIso.{u} _⦋0⦌) :
    lift (𝟙 _) (SSet.const v) ≫ coherentNerveCounitDeformation A =
      (coherentNerveAdjunction.homEquiv _ _).symm
        (verticallyDiscreteCylinderEndpoint (coherentNerve.obj A) v ≫
          coherentNerveHomotopy (coherentNerveAdjunction.unit.app (coherentNerve.obj A))) := by
  rw [coherentNerveAdjunction.homEquiv_naturality_left_symm]
  dsimp only [coherentNerveCounitDeformation]
  rw [← Category.assoc, ← realization_endpoint, Category.assoc, Iso.hom_inv_id_app_assoc]
  rfl

/-- At the source the deformation applies the counit and its section. -/
theorem coherentNerveCounitDeformation_source (A : SSet.{u}) :
    lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ coherentNerveCounitDeformation A =
      coherentNerveAdjunction.counit.app A ≫ coherentNerveCounitSection.app A := by
  rw [deformation_endpoint, unitHomotopy_source]
  have h := coherentNerveAdjunction.homEquiv_naturality_right_symm
    (𝟙 (coherentNerve.obj A)) (coherentNerveCounitSection.app A)
  rw [Category.id_comp, coherentNerveAdjunction.homEquiv_symm_id] at h
  exact h

/-- At the target the deformation recovers the identity on the realization. -/
theorem coherentNerveCounitDeformation_target (A : SSet.{u}) :
    lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ coherentNerveCounitDeformation A =
      𝟙 (coherentNerveRealization.obj (coherentNerve.obj A)) := by
  rw [deformation_endpoint, coherentNerveHomotopy_target,
    ← coherentNerveAdjunction.homEquiv_id, Equiv.symm_apply_apply]

private theorem counitAndSection_equivalences (A : SSet.{u}) :
    SSet.categoricalEquivalences (coherentNerveAdjunction.counit.app A) ∧
      SSet.categoricalEquivalences (coherentNerveCounitSection.app A) := by
  have hs : coherentNerveCounitSection.app A ≫ coherentNerveAdjunction.counit.app A = 𝟙 A :=
    congrArg (fun t => t.app A) coherentNerveCounitSection_comp_counit
  exact SSet.categoricalEquivalences_of_coherentDeformationRetraction hs
    (coherentNerveCounitDeformation A) (coherentNerveCounitDeformation_source A)
    (coherentNerveCounitDeformation_target A)

/-- The realization–coherent nerve counit is a categorical equivalence
at every simplicial set. -/
theorem coherentNerveCounit_categoricalEquivalence (A : SSet.{u}) :
    SSet.categoricalEquivalences (coherentNerveAdjunction.counit.app A) :=
  (counitAndSection_equivalences A).1

/-- The existing natural section is also a categorical equivalence. -/
theorem coherentNerveCounitSection_categoricalEquivalence (A : SSet.{u}) :
    SSet.categoricalEquivalences (coherentNerveCounitSection.app A) :=
  (counitAndSection_equivalences A).2

attribute [local instance high + 1] nativeNerveQCatEnrichedCategory

/-- The coherent nerve is a local equivalence on all native simplicial
homs of quasicategories, as in Proposition E.2.2(ii). -/
theorem coherentNerveNative_hom_categoricalEquivalence (A B : SSet.QCat.{u}) :
    SSet.categoricalEquivalences (coherentNerveNativeEnrichedFunctor.map A B) :=
  (coherentNerveCounit_categoricalEquivalence_iff_native_homs A).1
    (coherentNerveCounit_categoricalEquivalence A.obj) B

/-- On every pair of coherent nerves, zero row also induces a categorical
equivalence on native simplicial homs. -/
theorem rowZeroNative_hom_categoricalEquivalence_on_coherentNerves (A B : SSet.QCat.{u}) :
    SSet.categoricalEquivalences (rowZeroNativeEnrichedFunctor.map
      (coherentNerveNativeEnrichedFunctor.obj A) (coherentNerveNativeEnrichedFunctor.obj B)) :=
  (coherentNerveNative_hom_categoricalEquivalence_iff_zeroRow A B).1
    (coherentNerveNative_hom_categoricalEquivalence A B)

-- For the walking isomorphism, the realized cylinder has distinct
-- endpoint inclusions. Check both composites with the actual deformation.
example :
    let A := SSet.coherentIso.{0}
    let T := coherentNerveRealization.obj (coherentNerve.obj A)
    let i₀ := lift (𝟙 T) (SSet.const SSet.coherentIso.x₀)
    let i₁ := lift (𝟙 T) (SSet.const SSet.coherentIso.x₁)
    i₀ ≠ i₁ ∧
      i₀ ≫ coherentNerveCounitDeformation A =
        coherentNerveAdjunction.counit.app A ≫ coherentNerveCounitSection.app A ∧
      i₁ ≫ coherentNerveCounitDeformation A = 𝟙 T := by
  intro A T i₀ i₁
  refine ⟨?_, coherentNerveCounitDeformation_source A, coherentNerveCounitDeformation_target A⟩
  intro h
  have hv := congrArg (fun i ↦ i ≫ snd T SSet.coherentIso) h
  unfold i₀ i₁ at hv
  rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd] at hv
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hv (Opposite.op ⦋0⦌))
    ((coherentNerveCounitSection.app A).app _ SSet.coherentIso.x₀)
  change SSet.coherentIso.x₀ = SSet.coherentIso.x₁ at h₀
  exact Bool.false_ne_true (congrArg (fun v : SSet.coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) h₀)

example :
    let A : SSet.QCat.{0} := ⟨SSet.coherentIso, inferInstance⟩
    let B : SSet.QCat.{0} := ⟨nerve (Fin 3), inferInstance⟩
    SSet.categoricalEquivalences (coherentNerveNativeEnrichedFunctor.map A B) ∧
      SSet.categoricalEquivalences (rowZeroNativeEnrichedFunctor.map
        (coherentNerveNativeEnrichedFunctor.obj A) (coherentNerveNativeEnrichedFunctor.obj B)) := by
  intro A B
  exact ⟨coherentNerveNative_hom_categoricalEquivalence A B,
    rowZeroNative_hom_categoricalEquivalence_on_coherentNerves A B⟩

end LeanFormalizations.CompleteSegalSpaces
