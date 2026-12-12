module

public import LeanFormalizations.InfinityCosmos.QuasicategoryEnrichedLimits
public import LeanFormalizations.Quasicategories.CategoricalInverses

import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Representable equivalences of quasicategories

The native simplicial representables detect categorical equivalences.
This is the equivalence comparison in Riehl–Verity, *Elements of ∞-Category
Theory*, Proposition 1.2.10. We also prove it for the homotopy equivalences of
[Definition 1.1.23](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=24)
using evaluation at both vertices of the free-living isomorphism.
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

/-! ## Equivalences with the free-living isomorphism as interval -/

open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories

/-- Evaluation of a diagram in the exponential by the free-living isomorphism at a vertex. -/
@[expose]
noncomputable def coherentIsoEvaluation (Y : SSet.{u}) (i : coherentIso.{u} _⦋0⦌) :
    (ihom coherentIso.{u}).obj Y ⟶ Y :=
  lift (SSet.const i) (𝟙 _) ≫ (ihom.ev coherentIso.{u}).app Y

/-- Evaluation of a family recovers the corresponding endpoint of its cylinder. -/
theorem comp_coherentIsoEvaluation {X Y : SSet.{u}} (a : X ⟶ (ihom coherentIso.{u}).obj Y)
    (i : coherentIso.{u} _⦋0⦌) :
    a ≫ coherentIsoEvaluation Y i =
      lift (𝟙 X) (SSet.const i) ≫ (β_ X coherentIso.{u}).hom ≫ uncurry a := by
  rw [uncurry_eq, coherentIsoEvaluation, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1

/-- For a quasicategory target, two function-space vertices are isomorphic exactly
when the corresponding maps are the evaluations of one coherent isomorphism family. -/
theorem functionSpaceIsoClass_eq_iff_exists_coherentHomotopy {X Y : SSet.{u}}
    [Y.Quasicategory] (f g : X ⟶ Y) :
    functionSpaceIsoClass f = functionSpaceIsoClass g ↔
      ∃ a : X ⟶ (ihom coherentIso.{u}).obj Y,
        a ≫ coherentIsoEvaluation Y coherentIso.x₀ = f ∧
        a ≫ coherentIsoEvaluation Y coherentIso.x₁ = g := by
  constructor
  · intro h
    obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
    refine ⟨curry ((β_ X coherentIso.{u}).inv ≫ H), ?_, ?_⟩
    · rw [comp_coherentIsoEvaluation, uncurry_curry, Iso.hom_inv_id_assoc, h₀]
    · rw [comp_coherentIsoEvaluation, uncurry_curry, Iso.hom_inv_id_assoc, h₁]
  · rintro ⟨a, h₀, h₁⟩
    rw [comp_coherentIsoEvaluation] at h₀ h₁
    exact functionSpaceIsoClass_eq_of_coherentCylinder _ h₀ h₁

/-- Riehl–Verity, Definition 1.1.23. A single inverse comes with a coherent
isomorphism from the identity to the source composite and a coherent isomorphism
from the target composite to the identity. -/
@[expose]
def HasCoherentHomotopyInverse {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∃ (g : B ⟶ A) (α : A ⟶ (ihom coherentIso.{u}).obj A) (β : B ⟶ (ihom coherentIso.{u}).obj B),
    α ≫ coherentIsoEvaluation A coherentIso.x₀ = 𝟙 A ∧
    α ≫ coherentIsoEvaluation A coherentIso.x₁ = f ≫ g ∧
    β ≫ coherentIsoEvaluation B coherentIso.x₀ = g ≫ f ∧
    β ≫ coherentIsoEvaluation B coherentIso.x₁ = 𝟙 B

/-- The categorical-equivalence test on quasicategories agrees with the
coherent homotopy equivalences of Riehl–Verity, Definition 1.1.23. -/
theorem categoricalEquivalences_iff_hasCoherentHomotopyInverse
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    categoricalEquivalences f ↔ HasCoherentHomotopyInverse f := by
  rw [categoricalEquivalences_iff_exists_inverse]
  constructor
  · rintro ⟨g, hA, hB⟩
    obtain ⟨α, h₀, h₁⟩ := (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy _ _).1 hA.symm
    obtain ⟨β, k₀, k₁⟩ := (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy _ _).1 hB
    exact ⟨g, α, β, h₀, h₁, k₀, k₁⟩
  · rintro ⟨g, α, β, h₀, h₁, k₀, k₁⟩
    exact ⟨g, ((functionSpaceIsoClass_eq_iff_exists_coherentHomotopy _ _).2 ⟨α, h₀, h₁⟩).symm,
      (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy _ _).2 ⟨β, k₀, k₁⟩⟩

/-- The equivalence clause of Riehl–Verity, Proposition 1.2.10, with coherent
homotopy inverses both in the original quasicategories and on every representable. -/
theorem QCat.hasCoherentHomotopyInverse_iff_representable {A B : QCat.{u}} (f : A ⟶ B) :
    HasCoherentHomotopyInverse ((ObjectProperty.ι Quasicategory).map f) ↔
      ∀ X : QCat.{u},
        HasCoherentHomotopyInverse (((sHomFunctor (C := QCat.{u})).obj (op X)).map f) := by
  let : Quasicategory ((ObjectProperty.ι Quasicategory).obj A) := A.property
  let : Quasicategory ((ObjectProperty.ι Quasicategory).obj B) := B.property
  rw [← categoricalEquivalences_iff_hasCoherentHomotopyInverse,
    QCat.categoricalEquivalences_iff_representable]
  refine forall_congr' fun X ↦ ?_
  have h (Y : QCat.{u}) :
      Quasicategory (((sHomFunctor (C := QCat.{u})).obj (op X)).obj Y) := by
    let : Quasicategory Y.obj := Y.property
    exact inferInstanceAs (Quasicategory ((ihom X.obj).obj Y.obj))
  let := h A
  let := h B
  exact categoricalEquivalences_iff_hasCoherentHomotopyInverse _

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
