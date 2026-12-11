module

public import LeanFormalizations.CompleteSegalSpaces.CoherentEnrichedFunctors
public import LeanFormalizations.CompleteSegalSpaces.ModelComparison

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The simplicial coherent nerve on the fibrant models

Complete Segal spaces inherit the enrichment by zero rows of simplicial-space
internal homs. Quasicategories inherit the cartesian closed enrichment of
simplicial sets. In this scope the ambient coherent nerve action restricts
to a simplicially enriched functor on the actual full subcategories, as in
Riehl–Verity, *Elements of ∞-Category Theory*, E.2.2(ii).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The public complete Segal space category with its zero-row enrichment. -/
noncomputable scoped instance (priority := high) completeSegalSpaceRowZeroEnrichedOrdinary :
    EnrichedOrdinaryCategory SSet.{u} CompleteSegalSpace.{u} :=
  @instEnrichedOrdinaryCategoryFullSubcategory SSet.{u} _ _ RowZeroEnrichedSimplicialSpace.{u}
    _ rowZeroSimplicialSpaceEnrichedOrdinary IsCompleteSegalSpaceSpec

/-- Select the zero-row enrichment on the complete Segal space full subcategory. -/
noncomputable scoped instance (priority := high) completeSegalSpaceRowZeroEnrichedCategory :
    EnrichedCategory SSet.{u} CompleteSegalSpace.{u} :=
  completeSegalSpaceRowZeroEnrichedOrdinary.toEnrichedCategory

/-- The quasicategory full subcategory with the cartesian closed enrichment. -/
scoped instance (priority := high) qCatCartesianEnrichedOrdinary :
    EnrichedOrdinaryCategory SSet.{u} SSet.QCat.{u} :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{u}
    (ObjectProperty.FullSubcategory SSet.Quasicategory))

/-- Select the cartesian closed enrichment on the quasicategory full subcategory. -/
scoped instance (priority := high) qCatCartesianEnrichedCategory :
    EnrichedCategory SSet.{u} SSet.QCat.{u} :=
  qCatCartesianEnrichedOrdinary.toEnrichedCategory

set_option backward.isDefEq.respectTransparency false in
/-- The simplicial mapping space is the zero row of the ambient internal hom. -/
theorem completeSegalSpace_enriched_hom (X Y : CompleteSegalSpace.{u}) :
    (X ⟶[SSet.{u}] Y) = rowZero.obj ((ihom X.obj).obj Y.obj) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The coherent nerve restricts as a simplicially enriched functor on the
actual full subcategories. -/
noncomputable def coherentNerveOnQCatEnrichedFunctor :
    EnrichedFunctor SSet.{u} SSet.QCat.{u} CompleteSegalSpace.{u} where
  obj A := coherentNerveOnQCat.obj A
  map A B := coherentNerveEnrichedFunctor.map A.obj B.obj
  map_id A := coherentNerveEnrichedFunctor.map_id A.obj
  map_comp A B D := coherentNerveEnrichedFunctor.map_comp A.obj B.obj D.obj

set_option backward.isDefEq.respectTransparency false in
/-- The hom action of the restricted enriched nerve is the actual ambient hom action. -/
theorem coherentNerveOnQCatEnrichedFunctor_map (A B : SSet.QCat.{u}) :
    coherentNerveOnQCatEnrichedFunctor.map A B = coherentNerveSimplicialHomMap A.obj B.obj :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On vertices the restricted simplicial nerve gives the ordinary restricted nerve. -/
theorem coherentNerveOnQCatEnrichedFunctor_map_vertex {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    eHomEquiv SSet f ≫ coherentNerveOnQCatEnrichedFunctor.map A B =
      eHomEquiv SSet (coherentNerveOnQCat.map f) :=
  coherentNerveEnrichedFunctor_map_vertex f.hom

-- The ordinary collapse of the walking arrow acts on vertices. The enriched
-- action also retains the varying walking-arrow parameter of a family.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (Δ[1] : SSet.{u})
    let A : SSet.QCat.{u} := ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩
    let a := SSet.stdSimplex.isoNerve.{u} 1
    let c := SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (1 : Fin 2))
    let f : A ⟶ A := ObjectProperty.homMk (a.inv ≫ c ≫ a.hom)
    let w := curry (snd A.obj K ≫ a.hom)
    eHomEquiv SSet f ≫ coherentNerveOnQCatEnrichedFunctor.map A A =
        eHomEquiv SSet (coherentNerveOnQCat.map f) ∧
      uncurry (w ≫ coherentNerveOnQCatEnrichedFunctor.map A A ≫
        coherentNerveSimplicialHomRetraction A.obj A.obj) = snd A.obj K ≫ a.hom := by
  intro K A a c f w
  refine ⟨coherentNerveOnQCatEnrichedFunctor_map_vertex f, ?_⟩
  change uncurry (w ≫ coherentNerveSimplicialHomMap A.obj A.obj ≫
    coherentNerveSimplicialHomRetraction A.obj A.obj) = _
  rw [coherentNerveSimplicialHomMap_comp_retraction, Category.comp_id, uncurry_curry]

end LeanFormalizations.CompleteSegalSpaces
