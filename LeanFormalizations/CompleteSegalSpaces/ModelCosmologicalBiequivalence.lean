module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveCounitDeformation
public import LeanFormalizations.CompleteSegalSpaces.RowZeroLocalEquivalence

import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensor
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Cosmological biequivalences between complete Segal spaces and quasicategories

Riehl–Verity, *Elements of ∞-Category Theory*, Definitions 1.2.2 and 1.3.8
test equivalences by all simplicial representables. We use the actual enriched
hom maps of both model functors to prove Proposition E.2.2(i)–(ii).

For a complete Segal space `X`, extend the transpose of the recovery isomorphism
along the vertical-discreteness counit of the coherent nerve of its zero row.
The resulting map to `X` is an equivalence by the naturality of the local
zero-row comparison with respect to postcomposition.
-/

@[expose] public section

open CategoryTheory Enriched Limits MonoidalCategory SimplicialCategory
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u v w

namespace LeanFormalizations
open InfinityCosmos

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]

namespace InfinityCosmos

/-- Equivalence as in Definition 1.2.2, tested by the action of
postcomposition on each simplicial representable. -/
def IsRepresentableEquivalence {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ T : C, SSet.categoricalEquivalences ((eCoyoneda SSet.{v} T).map f)

/-- Every isomorphism induces isomorphisms on all simplicial representables. -/
theorem IsRepresentableEquivalence.of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsRepresentableEquivalence f :=
  fun _ ↦ SSet.categoricalEquivalences.of_isIso _

/-- The enriched hom action intertwines postcomposition with the action of
the underlying ordinary functor. -/
theorem eCoyoneda_map_naturality (F : EnrichedFunctor SSet.{v} C D)
    (T : C) {X Y : C} (f : X ⟶ Y) :
    (eCoyoneda SSet.{v} T).map f ≫ F.map T Y =
      F.map T X ≫ (eCoyoneda SSet.{v} (F.obj T)).map ((underlyingFunctor F).map f) := by
  have hv : eHomEquiv SSet.{v} ((underlyingFunctor F).map f) =
      eHomEquiv SSet.{v} f ≫ F.map X Y := by
    change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm _) = _
    exact Equiv.apply_symm_apply _ _
  change eHomWhiskerLeft SSet.{v} T f ≫ F.map T Y =
    F.map T X ≫ eHomWhiskerLeft SSet.{v} (F.obj T) ((underlyingFunctor F).map f)
  unfold eHomWhiskerLeft
  rw [Category.assoc, Category.assoc, F.map_comp, whiskerLeft_comp_tensorHom_assoc,
    rightUnitor_inv_comp_tensorHom_assoc, ← hv]
  rfl

/-- A local equivalence reflects equivalences detected by all simplicial
representables. Only the representables at image objects are needed. -/
theorem IsRepresentableEquivalence.of_map (F : EnrichedFunctor SSet.{v} C D)
    (hF : ∀ A B, SSet.categoricalEquivalences (F.map A B))
    {X Y : C} (f : X ⟶ Y) (hf : IsRepresentableEquivalence ((underlyingFunctor F).map f)) :
    IsRepresentableEquivalence f := by
  intro T
  apply SSet.categoricalEquivalences.of_postcomp _ _ (hF T Y)
  erw [eCoyoneda_map_naturality F T f]
  exact SSet.categoricalEquivalences.comp_mem _ _ (hF T X) (hf (F.obj T))

end InfinityCosmos

/-- A cosmological biequivalence in the sense of Definition 1.3.8. -/
structure CosmologicalFunctor.IsBiequivalence {K : InfinityCosmos C} {L : InfinityCosmos D}
    (F : CosmologicalFunctor K L) : Prop where
  /-- Every target is equivalent to the image of an object of the source. -/
  essSurj : ∀ Y : D, ∃ X : C, ∃ f : (underlyingFunctor F.enriched).obj X ⟶ Y,
    IsRepresentableEquivalence f
  /-- Every simplicial hom comparison is a categorical equivalence. -/
  localEquivalence : ∀ X Y, SSet.categoricalEquivalences (F.enriched.map X Y)

namespace CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- Any map between the zero rows of two complete Segal spaces lifts to a
map between the spaces by extending its transpose along the counit. -/
theorem rowZeroOnCompleteSegalSpaces_full : rowZeroOnCompleteSegalSpaces.{u}.Full where
  map_surjective {X Y} z := by
    let e := verticallyDiscreteAdjRowZero.homEquiv (rowZero.obj X.obj) Y.obj
    let a := e.symm z.hom
    let := hasLiftingProperty_terminal_verticallyDiscreteCounit X.property.1.1 Y.property
    let sq : CommSq a (verticallyDiscreteAdjRowZero.counit.app X.obj)
        (terminal.from Y.obj) (terminal.from X.obj) := ⟨terminal.hom_ext _ _⟩
    refine ⟨ObjectProperty.homMk sq.lift, ?_⟩
    apply (ObjectProperty.ι SSet.Quasicategory).map_injective
    change rowZero.map sq.lift = z.hom
    apply e.symm.injective
    rw [← Category.id_comp (rowZero.map sq.lift)]
    unfold e
    rw [Adjunction.homEquiv_naturality_right_symm]
    erw [Adjunction.homEquiv_symm_id]
    exact sq.fac_left

attribute [local instance] rowZeroOnCompleteSegalSpaces_full

/-- A choice of map from the coherent nerve of the zero row back to
the original complete Segal space, lifting the recovery isomorphism. -/
noncomputable def coherentNerveRowZeroComparison (X : CompleteSegalSpace.{u}) :
    coherentNerveOnQCat.obj (rowZeroOnCompleteSegalSpaces.obj X) ⟶ X :=
  rowZeroOnCompleteSegalSpaces.preimage
    (coherentNerveOnQCatCompRowZeroIso.hom.app (rowZeroOnCompleteSegalSpaces.obj X))

/-- The zero row of the chosen comparison is exactly the original
recovery isomorphism at the zero row of `X`. -/
theorem rowZero_map_coherentNerveRowZeroComparison (X : CompleteSegalSpace.{u}) :
    rowZeroOnCompleteSegalSpaces.map (coherentNerveRowZeroComparison X) =
      coherentNerveOnQCatCompRowZeroIso.hom.app (rowZeroOnCompleteSegalSpaces.obj X) :=
  rowZeroOnCompleteSegalSpaces.map_preimage _

/-- The comparison from the coherent nerve is an equivalence on every
native simplicial representable of complete Segal spaces. -/
theorem isRepresentableEquivalence_coherentNerveRowZeroComparison
    (X : CompleteSegalSpace.{u}) :
    IsRepresentableEquivalence (coherentNerveRowZeroComparison X) := by
  apply IsRepresentableEquivalence.of_map rowZeroNativeEnrichedFunctor
    rowZeroNative_hom_categoricalEquivalence
  rw [rowZeroEnrichedUnderlying_map, rowZero_map_coherentNerveRowZeroComparison]
  exact IsRepresentableEquivalence.of_isIso
    (coherentNerveOnQCatCompRowZeroIso.app (rowZeroOnCompleteSegalSpaces.obj X)).hom

/-- Zero row is a cosmological biequivalence (Proposition E.2.2(i)). -/
theorem rowZeroCosmologicalFunctor_isBiequivalence :
    rowZeroCosmologicalFunctor.{u}.IsBiequivalence where
  essSurj A := by
    let X := coherentNerveOnQCat.obj A
    let e := rowZeroEnrichedUnderlyingIso.app X ≪≫ coherentNerveOnQCatCompRowZeroIso.app A
    exact ⟨X, e.hom, IsRepresentableEquivalence.of_isIso e.hom⟩
  localEquivalence := rowZeroNative_hom_categoricalEquivalence

/-- The coherent nerve is a cosmological biequivalence (Proposition E.2.2(ii)). -/
theorem coherentNerveCosmologicalFunctor_isBiequivalence :
    coherentNerveCosmologicalFunctor.{u}.IsBiequivalence where
  essSurj X := ⟨rowZeroOnCompleteSegalSpaces.obj X, coherentNerveRowZeroComparison X,
    isRepresentableEquivalence_coherentNerveRowZeroComparison X⟩
  localEquivalence := coherentNerveNative_hom_categoricalEquivalence

-- Test both local actions on the walking isomorphism and the zero row
-- of its native interval cotensor. At that cotensor check the chosen
-- equivalence on its actual representable as well as its prescribed row.
example :
    let A : SSet.QCat.{0} := ⟨SSet.coherentIso, inferInstance⟩
    let X := coherentNerveOnQCat.obj A
    let Y := completeSegalSpaceCotensorObj (Δ[1] : SSet.{0}) X
    let B := rowZeroOnCompleteSegalSpaces.obj Y
    let f := coherentNerveRowZeroComparison Y
    IsIso (coherentNerveOnQCatCompRowZeroIso.hom.app A) ∧
      rowZeroOnCompleteSegalSpaces.map f = coherentNerveOnQCatCompRowZeroIso.hom.app B ∧
      SSet.categoricalEquivalences ((eCoyoneda SSet.{0} Y).map f) ∧
      SSet.categoricalEquivalences (rowZeroCosmologicalFunctor.enriched.map X Y) ∧
      SSet.categoricalEquivalences (coherentNerveCosmologicalFunctor.enriched.map A B) := by
  intro A X Y B f
  exact ⟨inferInstanceAs (IsIso (coherentNerveOnQCatCompRowZeroIso.app A).hom),
    rowZero_map_coherentNerveRowZeroComparison Y,
    isRepresentableEquivalence_coherentNerveRowZeroComparison Y Y,
    rowZeroCosmologicalFunctor_isBiequivalence.localEquivalence X Y,
    coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence A B⟩

end CompleteSegalSpaces
end LeanFormalizations
