module

public import LeanFormalizations.CompleteSegalSpaces.RowZeroLocalEquivalenceCriterion

import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentNervePoset
import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Coherent realization preserves monomorphisms

The coherent nerve sends simplicial trivial fibrations to trivial Reedy
fibrations. Transposing lifting problems gives the cofibration part of
the realization–nerve comparison in Riehl–Verity, *Elements of ∞-Category
Theory*, E.2.2(ii), pp. 538–539, citing Joyal–Tierney [64, 4.12].

In particular, realization takes the counit of (E.2.3) to a monomorphism.
This identifies its categorical anodyneness with the zero-row tests into
coherent nerves from Definition 1.3.8(ii) and the proof of E.1.2.
-/

public section

open CategoryTheory MorphismProperty Opposite
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The left Kan extension defining coherent realization takes every
bisimplicial monomorphism to a simplicial monomorphism. -/
instance coherentNerveRealization_preservesMonomorphisms :
    coherentNerveRealization.{u}.PreservesMonomorphisms where
  preserves i hi := by
    change monomorphisms SSet.{u} (coherentNerveRealization.map i)
    rw [← SSet.boundary_rlp_llp_eq_monomorphisms, ← SSet.rlp_monomorphisms]
    intro A B p hp
    apply (coherentNerveAdjunction.hasLiftingProperty_iff i p).2
    exact (isReedyTrivialFibration_iff_rlp_monomorphisms _).1
      (coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms hp) i hi

/-- In each bidegree, evaluation at the first vertical vertex retracts
the constant simplex. This suffices for monicity of the counit. -/
instance mono_verticallyDiscreteAdjRowZero_counit_app (X : BisimplicialSet.{u}) :
    Mono (verticallyDiscreteAdjRowZero.counit.app X) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro m
  apply (NatTrans.mono_iff_mono_app _).2
  intro n
  rw [verticallyDiscreteAdjRowZero_counit_app]
  let i : ⦋0⦌ ⟶ n.unop := SimplexCategory.const _ _ 0
  have h : i ≫ SimplexCategory.isTerminalZero.from n.unop = 𝟙 _ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  apply mono_of_mono_fac (f := (X.obj m).map i.op) (h := 𝟙 _)
  rw [← Functor.map_comp, ← op_comp, h, op_id, (X.obj m).map_id]

/-- The coherent realization of the vertically discrete counit is mono
before imposing any fibrancy condition. -/
theorem mono_realizedVerticallyDiscreteCounit (X : BisimplicialSet.{u}) :
    Mono (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X)) :=
  inferInstance

attribute [local instance high + 1] nativeNerveQCatEnrichedCategory

/-- The realized counit is a categorical anodyne extension exactly when
all the native zero-row hom maps into coherent nerves are categorical
equivalences. -/
theorem realizedVerticallyDiscreteCounit_categoricalAnodyne_iff_native_homs
    (X : CompleteSegalSpace.{u}) :
    SSet.categoricalAnodyneExtensions
        (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X.obj)) ↔
      ∀ B : SSet.QCat.{u}, SSet.categoricalEquivalences
        (rowZeroNativeEnrichedFunctor.map X (coherentNerveNativeEnrichedFunctor.obj B)) := by
  rw [← realizedVerticallyDiscreteCounit_categoricalEquivalence_iff_native_homs]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mono_realizedVerticallyDiscreteCounit X.obj, h⟩⟩

-- The vertical interval has a nondegenerate edge outside the image of
-- its counit. Realization still takes the counit to a monomorphism.
example :
    let X := (Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{0})
    let f := verticallyDiscreteAdjRowZero.counit.app X
    let z := SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)
    Mono (coherentNerveRealization.map f) ∧
      z ∉ Set.range ((f.app (op ⦋1⦌)).app (op ⦋1⦌)) := by
  intro X f z
  refine ⟨mono_realizedVerticallyDiscreteCounit X, ?_⟩
  dsimp only [f]
  rw [verticallyDiscreteAdjRowZero_counit_app]
  intro hz
  have hn : z ∈ (Δ[1] : SSet.{0}).nonDegenerate 1 :=
    SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  exact hn ⟨0, Nat.zero_lt_one, SimplexCategory.isTerminalZero.from _, hz⟩

-- For the walking arrow, use the actual native hom comparisons out
-- of its coherent nerve to test the reverse implication.
example :
    let A : SSet.QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
    let X := coherentNerveNativeEnrichedFunctor.obj A
    SSet.categoricalAnodyneExtensions
      (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X.obj)) := by
  intro A X
  apply (realizedVerticallyDiscreteCounit_categoricalAnodyne_iff_native_homs X).2
  intro B
  exact (coherentNerveNative_hom_categoricalEquivalence_iff_zeroRow A B).1
    (coherentNerveNative_hom_categoricalEquivalence_of_poset (Fin 2) B)

end LeanFormalizations.CompleteSegalSpaces
