module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveCosmologicalFunctor
public import LeanFormalizations.CompleteSegalSpaces.RowZeroCosmologicalFunctor
public import LeanFormalizations.CompleteSegalSpaces.RowZeroCotensor
public import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences

import LeanFormalizations.CompleteSegalSpaces.CoherentNervePoset
import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationProjection

/-!
# The zero-row hom map as restriction along the counit

We compute the precomposition triangle of Riehl–Verity, *Elements of
∞-Category Theory*, proof of E.1.2 (p. 532), for the adjunction (E.2.3)
of E.2.2(i) (p. 538). The cotensor comparison supplies the enriched
transpose as in A.4.6 and E.1.4. This gives a criterion for the local
condition in Definition 1.3.8(ii). For coherent nerve targets, the test
reduces to the coherent realization of the vertically discrete counit.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (prodComparison lift_map lift_fst_snd)
open scoped LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

local instance : Limits.PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

attribute [local instance high + 1] nativeNerveQCatEnrichedCategory

/-- The zero-row exponential comparison is restriction along the vertically
discrete counit followed by the cotensor isomorphism. -/
theorem rowZeroSimplicialHomMap_eq_preCounit (X Y : BisimplicialSet.{u}) :
    rowZeroSimplicialHomMap X Y =
      rowZero.map ((pre (verticallyDiscreteAdjRowZero.counit.app X)).app Y) ≫
        (rowZeroVerticallyDiscreteCotensorIso (rowZero.obj X)).hom.app Y := by
  apply uncurry_injective
  rw [rowZeroSimplicialHomMap, uncurry_expComparison, rowZeroVerticallyDiscreteCotensorIso_uncurry]
  -- Transpose restriction and evaluate it on the two counit components.
  let a := verticallyDiscreteAdjRowZero.{u}
  have hAdj {S T : BisimplicialSet.{u}} (f : S ⟶ T) :
      (a.homEquiv (rowZero.obj S) T).symm (rowZero.map f) = a.counit.app S ≫ f :=
    a.counit.naturality f
  rw [hAdj, uncurry_pre_app, uncurry_eq, ← tensorHom_def_assoc, ← Category.assoc,
    Adjunction.homEquiv_naturality_right]
  -- The two projections transpose to the original projections.
  symm
  rw [prodComparison, lift_map, rowZero_homEquiv_lift,
    ← Adjunction.homEquiv_symm_apply, ← Adjunction.homEquiv_symm_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, lift_fst_snd, Category.id_comp]

/-- For any pair of complete Segal spaces the native zero-row hom map is
a categorical equivalence exactly when the zero row of restriction is. -/
theorem rowZeroNative_hom_categoricalEquivalence_iff_preCounit
    (X Y : CompleteSegalSpace.{u}) :
    SSet.categoricalEquivalences (rowZeroNativeEnrichedFunctor.map X Y) ↔
      SSet.categoricalEquivalences
        (rowZero.map ((pre (verticallyDiscreteAdjRowZero.counit.app X.obj)).app Y.obj)) := by
  change SSet.categoricalEquivalences (rowZeroSimplicialHomMap X.obj Y.obj) ↔ _
  rw [rowZeroSimplicialHomMap_eq_preCounit, SSet.categoricalEquivalences.cancel_right_of_respectsIso]

private theorem rowZeroNative_hom_nerve_iff_preRealizedCounit
    (X : CompleteSegalSpace.{u}) (B : SSet.QCat.{u}) :
    SSet.categoricalEquivalences
        (rowZeroNativeEnrichedFunctor.map X (coherentNerveNativeEnrichedFunctor.obj B)) ↔
      SSet.categoricalEquivalences
        ((pre (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X.obj))).app B.obj) := by
  rw [rowZeroNative_hom_categoricalEquivalence_iff_preCounit]
  let f := verticallyDiscreteAdjRowZero.counit.app X.obj
  apply SSet.categoricalEquivalences.arrow_mk_iso_iff
  exact Arrow.isoMk ((coherentNerveMappingSpaceIso X.obj).app B.obj)
    ((coherentNerveMappingSpaceIso (verticallyDiscrete.obj (rowZero.obj X.obj))).app B.obj)
    (NatTrans.congr_app (coherentNerveMappingSpaceIso_natural_source f) B.obj).symm

/-- The realized vertically discrete counit at a complete Segal space is a
categorical equivalence iff zero row acts by categorical equivalences on
all its simplicial homs into coherent nerves of quasicategories. -/
theorem realizedVerticallyDiscreteCounit_categoricalEquivalence_iff_native_homs
    (X : CompleteSegalSpace.{u}) :
    SSet.categoricalEquivalences
        (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X.obj)) ↔
      ∀ B : SSet.QCat.{u}, SSet.categoricalEquivalences
        (rowZeroNativeEnrichedFunctor.map X (coherentNerveNativeEnrichedFunctor.obj B)) := by
  rw [SSet.categoricalEquivalences_iff_pre]
  constructor
  · intro h B
    exact (rowZeroNative_hom_nerve_iff_preRealizedCounit X B).2 (@h B.obj B.property)
  · intro h Q hQ
    exact (rowZeroNative_hom_nerve_iff_preRealizedCounit X ⟨Q, hQ⟩).1 (h ⟨Q, hQ⟩)

-- The walking arrow gives an invertible counit. Test the induced native
-- map on the whole simplicial hom into the nerve of a three-element chain.
example :
    let A : SSet.QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
    let B : SSet.QCat.{0} := ⟨nerve (Fin 3), inferInstance⟩
    let X := coherentNerveNativeEnrichedFunctor.obj A
    SSet.categoricalEquivalences
        (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X.obj)) ∧
      SSet.categoricalEquivalences
        (rowZeroNativeEnrichedFunctor.map X (coherentNerveNativeEnrichedFunctor.obj B)) := by
  intro A B X
  let : IsIso (verticallyDiscreteAdjRowZero.counit.app X.obj) :=
    isIso_verticallyDiscreteCounit_poset_nerve (Fin 2)
  have h : SSet.categoricalEquivalences
      (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X.obj)) :=
    SSet.categoricalEquivalences.of_isIso _
  exact ⟨h, (realizedVerticallyDiscreteCounit_categoricalEquivalence_iff_native_homs X).1 h B⟩

end LeanFormalizations.CompleteSegalSpaces
