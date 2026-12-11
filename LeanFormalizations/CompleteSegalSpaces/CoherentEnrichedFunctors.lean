module

public import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationSimplicialAction
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Coherent realization and nerve as simplicial functors

The cartesian closed enrichment on simplicial spaces is transported along the
strong monoidal zero-row functor. Its enriched identities and composition use
the inverse terminal and product comparisons. With the cartesian closed
enrichment on simplicial sets, the established hom actions give Mathlib
enriched functors.

Open the `LeanFormalizations.CompleteSegalSpaces` scope to select these
enrichments. They underlie the simplicial adjunction in Riehl–Verity,
*Elements of ∞-Category Theory*, A.4.6 and E.2.2(ii).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Limits (PreservesLimits)
open CartesianMonoidalCategory (snd lift prodComparison terminalComparison)
open scoped MonoidalClosed Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The cartesian closed enrichment on the simplicial-set side of the comparison. -/
scoped instance (priority := high) simplicialSetCartesianEnrichedCategory :
    EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- Ordinary simplicial maps are vertices in the cartesian closed enrichment. -/
scoped instance (priority := high) simplicialSetCartesianEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance : PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

/-- The strong monoidal structure from the finite products preserved by row zero. -/
noncomputable scoped instance rowZeroMonoidal : rowZero.{u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts rowZero

/-- Simplicial spaces enriched in simplicial sets by taking the zero row of the internal hom. -/
abbrev RowZeroEnrichedSimplicialSpace :=
  TransportEnrichment rowZero.{u} (SimplicialObject SSet.{u})

private theorem rowZero_ε :
    Functor.LaxMonoidal.ε rowZero.{u} = inv (terminalComparison rowZero) := by
  rw [Functor.Monoidal.ε_of_cartesianMonoidalCategory]
  exact (Iso.inv_eq_inv _ (asIso (terminalComparison rowZero))).2
    (CartesianMonoidalCategory.preservesTerminalIso_hom rowZero)

private theorem rowZero_μ (X Y : SimplicialObject SSet.{u}) :
    Functor.LaxMonoidal.μ rowZero X Y = inv (prodComparison rowZero X Y) := by
  rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory]
  exact (Iso.inv_eq_inv _ (asIso (prodComparison rowZero X Y))).2
    (CartesianMonoidalCategory.prodComparisonIso_hom rowZero X Y)

private theorem realization_preserves_id (X : SimplicialObject SSet.{u}) :
    (Functor.LaxMonoidal.ε rowZero ≫ rowZero.map (MonoidalClosed.id X)) ≫
      coherentRealizationSimplicialHomMap X X = MonoidalClosed.id (coherentNerveRealization.obj X) := by
  rw [rowZero_ε, Category.assoc]
  simpa only [coherentNerveRealization.map_id, curry'_id] using
    coherentRealizationSimplicialHomMap_curry' (𝟙 X)

private theorem realization_preserves_comp (X Y Z : SimplicialObject SSet.{u}) :
    (Functor.LaxMonoidal.μ rowZero ((ihom X).obj Y) ((ihom Y).obj Z) ≫
      rowZero.map (MonoidalClosed.comp X Y Z)) ≫ coherentRealizationSimplicialHomMap X Z =
    (coherentRealizationSimplicialHomMap X Y ⊗ₘ coherentRealizationSimplicialHomMap Y Z) ≫
      MonoidalClosed.comp (coherentNerveRealization.obj X) (coherentNerveRealization.obj Y)
        (coherentNerveRealization.obj Z) := by
  rw [rowZero_μ, Category.assoc]
  exact coherentRealizationSimplicialHomMap_comp X Y Z

private theorem nerve_preserves_id (A : SSet.{u}) :
    MonoidalClosed.id A ≫ coherentNerveSimplicialHomMap A A =
      Functor.LaxMonoidal.ε rowZero ≫ rowZero.map (MonoidalClosed.id (coherentNerve.obj A)) := by
  rw [rowZero_ε]
  simpa only [coherentNerve.map_id, curry'_id] using
    coherentNerveSimplicialHomMap_curry' (𝟙 A)

private theorem nerve_preserves_comp (A B D : SSet.{u}) :
    MonoidalClosed.comp A B D ≫ coherentNerveSimplicialHomMap A D =
      (coherentNerveSimplicialHomMap A B ⊗ₘ coherentNerveSimplicialHomMap B D) ≫
        (Functor.LaxMonoidal.μ rowZero
          ((ihom (coherentNerve.obj A)).obj (coherentNerve.obj B))
          ((ihom (coherentNerve.obj B)).obj (coherentNerve.obj D)) ≫
          rowZero.map (MonoidalClosed.comp (coherentNerve.obj A) (coherentNerve.obj B)
            (coherentNerve.obj D))) := by
  rw [rowZero_μ]
  exact coherentNerveSimplicialHomMap_comp A B D

/-- The vertically discrete adjunction identifies vertices in the zero row. -/
noncomputable def rowZeroUnitHomEquiv (W : SimplicialObject SSet.{u}) :
    (𝟙_ (SimplicialObject SSet.{u}) ⟶ W) ≃ (𝟙_ SSet.{u} ⟶ rowZero.obj W) :=
  ((asIso (terminalComparison verticallyDiscrete.{u})).symm.homCongr (Iso.refl W)).trans
    (verticallyDiscreteAdjRowZero.homEquiv _ W)

/-- The adjunction bijection is the canonical monoidal unit followed by zero row. -/
theorem rowZeroUnitHomEquiv_apply (W : SimplicialObject SSet.{u})
    (f : 𝟙_ (SimplicialObject SSet.{u}) ⟶ W) :
    rowZeroUnitHomEquiv W f = Functor.LaxMonoidal.ε rowZero ≫ rowZero.map f := by
  let t := terminalComparison verticallyDiscrete.{u}
  let a := verticallyDiscreteAdjRowZero.{u}
  have hu : a.unit.app (𝟙_ SSet.{u}) ≫ rowZero.map t = Functor.LaxMonoidal.ε rowZero := by
    apply (cancel_mono (terminalComparison rowZero)).1
    exact CartesianMonoidalCategory.toUnit_unique _ _
  change a.homEquiv _ W (t ≫ f ≫ 𝟙 W) = _
  rw [Category.comp_id, Adjunction.homEquiv_unit, rowZero.map_comp, ← Category.assoc]
  rw [hu]

/-- Morphisms of simplicial spaces are the vertices of their zero-row homs. -/
noncomputable scoped instance rowZeroSimplicialSpaceEnrichedOrdinary :
    EnrichedOrdinaryCategory SSet.{u} RowZeroEnrichedSimplicialSpace.{u} :=
  TransportEnrichment.enrichedOrdinaryCategory (SimplicialObject SSet.{u}) rowZero
    rowZeroUnitHomEquiv rowZeroUnitHomEquiv_apply

set_option backward.isDefEq.respectTransparency false in
/-- Coherent realization with its actual simplicial action on mapping spaces. -/
@[expose] noncomputable def coherentRealizationEnrichedFunctor :
    EnrichedFunctor SSet.{u} RowZeroEnrichedSimplicialSpace.{u} SSet.{u} where
  obj X := coherentNerveRealization.obj X
  map X Y := coherentRealizationSimplicialHomMap X Y
  map_id X := by exact realization_preserves_id X
  map_comp X Y Z := by
    erw [TransportEnrichment.eComp_eq rowZero X Y Z,
      MonoidalClosed.enrichedCategorySelf_comp (C := SimplicialObject SSet.{u}),
      MonoidalClosed.enrichedCategorySelf_comp (C := SSet.{u})]
    exact realization_preserves_comp X Y Z

set_option backward.isDefEq.respectTransparency false in
/-- Coherent nerve with its actual simplicial action on mapping spaces. -/
@[expose] noncomputable def coherentNerveEnrichedFunctor :
    EnrichedFunctor SSet.{u} SSet.{u} RowZeroEnrichedSimplicialSpace.{u} where
  obj A := coherentNerve.obj A
  map A B := coherentNerveSimplicialHomMap A B
  map_id A := by exact nerve_preserves_id A
  map_comp A B D := by
    let NA : RowZeroEnrichedSimplicialSpace.{u} := coherentNerve.obj A
    let NB : RowZeroEnrichedSimplicialSpace.{u} := coherentNerve.obj B
    let ND : RowZeroEnrichedSimplicialSpace.{u} := coherentNerve.obj D
    change eComp SSet A B D ≫ coherentNerveSimplicialHomMap A D =
      (coherentNerveSimplicialHomMap A B ⊗ₘ coherentNerveSimplicialHomMap B D) ≫ eComp SSet NA NB ND
    erw [TransportEnrichment.eComp_eq rowZero NA NB ND,
      MonoidalClosed.enrichedCategorySelf_comp (C := SimplicialObject SSet.{u}),
      MonoidalClosed.enrichedCategorySelf_comp (C := SSet.{u})]
    exact nerve_preserves_comp A B D

set_option backward.isDefEq.respectTransparency false in
/-- At vertices, enriched realization is the ordinary coherent realization. -/
theorem coherentRealizationEnrichedFunctor_map_vertex
    {X Y : RowZeroEnrichedSimplicialSpace.{u}} (f : X ⟶ Y) :
    eHomEquiv SSet f ≫ coherentRealizationEnrichedFunctor.map X Y =
      eHomEquiv SSet (coherentNerveRealization.map f) := by
  change rowZeroUnitHomEquiv _ (curry' (C := SimplicialObject SSet.{u}) f) ≫
    coherentRealizationSimplicialHomMap X Y = curry' (coherentNerveRealization.map f)
  rw [rowZeroUnitHomEquiv_apply, rowZero_ε, Category.assoc]
  exact coherentRealizationSimplicialHomMap_curry' f

set_option backward.isDefEq.respectTransparency false in
/-- At vertices, the enriched nerve is the ordinary coherent nerve. -/
theorem coherentNerveEnrichedFunctor_map_vertex {A B : SSet.{u}} (f : A ⟶ B) :
    eHomEquiv SSet f ≫ coherentNerveEnrichedFunctor.map A B =
      eHomEquiv SSet (C := RowZeroEnrichedSimplicialSpace.{u}) (coherentNerve.map f) := by
  change curry' f ≫ coherentNerveSimplicialHomMap A B =
    rowZeroUnitHomEquiv _ (curry' (coherentNerve.map f))
  rw [rowZeroUnitHomEquiv_apply, rowZero_ε]
  exact coherentNerveSimplicialHomMap_curry' f

-- The vertex comparison recovers the nerve of a nonidentity coface.
example :
    let f : (Δ[1] : SSet.{u}) ⟶ Δ[2] :=
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
    eHomEquiv SSet f ≫ coherentNerveEnrichedFunctor.map Δ[1] Δ[2] =
      eHomEquiv SSet (C := RowZeroEnrichedSimplicialSpace.{u}) (coherentNerve.map f) := by
  intro f
  exact coherentNerveEnrichedFunctor_map_vertex f

-- The packaged nerve composes two families over the same walking arrow.
-- Retracting the resulting family recovers the parameter in both coordinates.
set_option backward.isDefEq.respectTransparency false in
example :
    let A := (Δ[0] : SSet.{u})
    let K := (Δ[1] : SSet.{u})
    let B := K ⊗ K
    let F := coherentNerveEnrichedFunctor.{u}
    let f : K ⟶ (ihom A).obj K := curry (snd A K)
    let g : K ⟶ (ihom K).obj B := curry (𝟙 B)
    uncurry ((lift (f ≫ F.map A K) (g ≫ F.map K B) ≫ eComp SSet (F.obj A) (F.obj K) (F.obj B)) ≫
        coherentNerveSimplicialHomRetraction A B) = lift (snd A K) (snd A K) := by
  intro A K B F f g
  rw [← CartesianMonoidalCategory.lift_map_assoc, Category.assoc, ← F.map_comp]
  change uncurry (lift f g ≫ MonoidalClosed.comp A K B ≫ coherentNerveSimplicialHomMap A B ≫
    coherentNerveSimplicialHomRetraction A B) = _
  rw [coherentNerveSimplicialHomMap_comp_retraction, Category.comp_id, uncurry_lift_comp]
  simp only [f, g, uncurry_curry]
  exact Category.comp_id _

end LeanFormalizations.CompleteSegalSpaces
