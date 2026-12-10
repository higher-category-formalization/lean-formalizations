module

public import LeanFormalizations.InfinityCosmos.QuasicategoryEnrichedLimits
public import LeanFormalizations.Quasicategories.CategoricalInverses

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Representable equivalences of quasicategories

The native simplicial representables detect categorical equivalences.
This is the equivalence comparison in Riehl–Verity, *Elements of ∞-Category
Theory*, Proposition 1.2.10, using the project's categorical-equivalence test.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed Opposite SimplicialCategory
open scoped Simplicial

universe u

namespace SSet

private theorem ihomCurryIso_naturality (X K : SSet.{u}) {A B : SSet.{u}} (f : A ⟶ B) :
    (ihom (X ⊗ K)).map f ≫ (ihomCurryIso X K B).hom =
      (ihomCurryIso X K A).hom ≫ (ihom K).map ((ihom X).map f) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_right, uncurry_natural_right]
  simp only [ihomCurryIso_hom, uncurry_uncurry_ihomCurry]
  rw [associator_inv_naturality_right_assoc]
  simp only [Category.assoc]
  simpa only [Functor.comp_map, Functor.id_map] using!
    congrArg (fun g ↦ (α_ X K ((ihom (X ⊗ K)).obj A)).inv ≫ g)
      ((ihom.ev (X ⊗ K)).naturality f)

/-- Postcomposition with a categorical equivalence of quasicategories is a
categorical equivalence of function quasicategories for any simplicial source. -/
theorem categoricalEquivalences.ihom_map {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {f : A ⟶ B} (hf : categoricalEquivalences f) (X : SSet.{u}) :
    categoricalEquivalences ((ihom X).map f) := by
  apply (categoricalEquivalences_iff_postcomposition _).2
  intro K
  let test := hoFunctor ⋙ isomorphismClasses
  have h : IsIso (test.map ((ihom (X ⊗ K)).map f)) :=
    (CategoryTheory.isIso_iff_bijective _).2
      ((categoricalEquivalences_iff_postcomposition f).1 hf (X ⊗ K))
  have square := congrArg test.map (ihomCurryIso_naturality X K f)
  simp only [Functor.map_comp] at square
  have : IsIso (test.map (ihomCurryIso X K A).hom ≫
      test.map ((ihom K).map ((ihom X).map f))) := by
    rw [← square]
    infer_instance
  exact (CategoryTheory.isIso_iff_bijective _).1
    (IsIso.of_isIso_comp_left (test.map (ihomCurryIso X K A).hom) _)

private theorem quasicategory_of_isTerminal {X : SSet.{u}} (h : IsTerminal X) : Quasicategory X := by
  let : IsIso (terminal.from X) := isIso_of_isTerminal h terminalIsTerminal _
  exact (quasicategory_iff_innerFibration _).2
    ((innerFibration_iff _).2 (innerFibrations.of_isIso _))

/-- The underlying map of quasicategories is a categorical equivalence iff
each native simplicial representable sends it to a categorical equivalence. -/
theorem QCat.categoricalEquivalences_iff_representable {A B : QCat.{u}} (f : A ⟶ B) :
    categoricalEquivalences ((ObjectProperty.ι Quasicategory).map f) ↔
      ∀ X : QCat.{u},
        categoricalEquivalences (((sHomFunctor (C := QCat.{u})).obj (op X)).map f) := by
  let ι : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
  have map_iff (X : QCat.{u}) :
      categoricalEquivalences (((sHomFunctor (C := QCat.{u})).obj (op X)).map f) ↔
        categoricalEquivalences ((ihom X.obj).map (ι.map f)) :=
    categoricalEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk ((QCat.sHomFunctorIso X).app A) ((QCat.sHomFunctorIso X).app B)
        ((QCat.sHomFunctorIso X).hom.naturality f).symm)
  simp only [map_iff]
  refine ⟨?_, ?_⟩
  · intro hf X
    let : Quasicategory (ι.obj A) := A.property
    let : Quasicategory (ι.obj B) := B.property
    exact categoricalEquivalences.ihom_map (f := ι.map f) hf X.obj
  · intro h
    let pt : QCat.{u} := ⟨𝟙_ SSet.{u},
      quasicategory_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit⟩
    let e : 𝟭 SSet.{u} ≅ ihom (𝟙_ SSet.{u}) := unitNatIso
    exact (categoricalEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk' (ι.map f) ((ihom (𝟙_ SSet.{u})).map (ι.map f))
        (e.app (ι.obj A)) (e.app (ι.obj B)) (e.hom.naturality (ι.map f)).symm)).2 (h pt)

-- The non-surjective vertex inclusion of the walking coherent isomorphism
-- becomes a categorical equivalence after applying every representable.
example (X : QCat.{u}) :
    let A : QCat.{u} := ⟨Δ[0], quasicategory_of_isTerminal stdSimplex.isTerminalObj₀⟩
    let B : QCat.{u} := ⟨coherentIso, inferInstance⟩
    let f : A ⟶ B := ObjectProperty.homMk coherentIso.sourceInclusion
    categoricalEquivalences (((sHomFunctor (C := QCat.{u})).obj (op X)).map f) := by
  intro A B f
  have hf : categoricalEquivalences ((ObjectProperty.ι Quasicategory).map f) :=
    coherentIso.categoricalEquivalence_sourceInclusion
  exact (QCat.categoricalEquivalences_iff_representable f).1 hf X

end SSet
