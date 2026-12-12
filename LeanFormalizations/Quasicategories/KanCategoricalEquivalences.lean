module

public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Categorical equivalences and Kan replacement

In the Kan model of the homotopy category, restriction into Kan complexes
detects invertibility. This compares the categorical-equivalence test with
its restriction to Kan targets and gives the replacement-unit criterion of
[HTT §1.2.5](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap1sec2-language.tex#L641-L666).
The comparison with weak homotopy equivalences defined by geometric
realization remains a separate question.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories

universe u

namespace SSet

/-- Restriction into a Kan complex along an anodyne extension lifts against
every monomorphism, by the pushout-product adjunction. -/
theorem anodyneExtensions.rlp_pre {A B Q : SSet.{u}} [Q.KanComplex]
    {i : A ⟶ B} (hi : anodyneExtensions i) :
    (monomorphisms SSet.{u}).rlp ((pre i).app Q) := by
  let sq := Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from Q) terminalIsTerminal
  intro K L j hj
  let : Mono j := hj
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  change HasLiftingProperty j sq.π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff pp sq]
  exact anodyneExtensions_pushoutObjObjι' pp hi _ (mem_fibrations _)

/-- Into a Kan complex, isomorphism of function-space vertices is equivalent
to ordinary simplicial homotopy, with no condition on the source. -/
theorem functionSpaceIsoClass_eq_iff_homotopy_of_kan {A Q : SSet.{u}} [Q.KanComplex]
    (f g : A ⟶ Q) :
    functionSpaceIsoClass f = functionSpaceIsoClass g ↔ Nonempty (SSet.Homotopy f g) := by
  constructor
  · intro h
    obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
    exact ⟨homotopyOfCoherentCylinder H h₀ h₁⟩
  · rintro ⟨H⟩
    -- Compare the cylinder to the constant one at the second endpoint, then evaluate at the first.
    have hi : anodyneExtensions (SSet.ι₁ (X := A)) :=
      rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_terminalCylinderEndpoint A)
    have h : functionSpaceIsoClass H.h = functionSpaceIsoClass (fst A Δ[1] ≫ g) := by
      apply (bijective_hoIsoClasses_of_rlp_monomorphisms (hi.rlp_pre (Q := Q))).injective
      rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, H.h₁, SSet.ι₁_fst_assoc]
    have he := congrArg (fun z ↦ (hoFunctor ⋙ isomorphismClasses).map
      ((pre (SSet.ι₀ (X := A))).app Q) z) h
    simpa only [pre_functionSpaceIsoClass, H.h₀, SSet.ι₀_fst_assoc] using he

/-- Between Kan complexes, the categorical-equivalence test is precisely
the existence of a simplicial homotopy inverse. -/
theorem categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan
    {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    categoricalEquivalences f ↔ HasSimplicialHomotopyInverse f := by
  rw [categoricalEquivalences_iff_exists_inverse]
  simp only [HasSimplicialHomotopyInverse, functionSpaceIsoClass_eq_iff_homotopy_of_kan]

end SSet

namespace LeanFormalizations.Quasicategories

open SSet

private theorem kanRestriction_iff_replacement {A B : SSet.{u}} (f : A ⟶ B)
    (Q : SSet.{u}) [Q.KanComplex] :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((pre f).app Q)) ↔
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((pre (kanReplacement.map f)).app Q)) := by
  let T := hoFunctor ⋙ isomorphismClasses
  have unit (X : SSet.{u}) : IsIso (T.map ((pre (kanReplacementUnit.app X)).app Q)) :=
    (CategoryTheory.isIso_iff_bijective _).mpr
      (bijective_hoIsoClasses_of_rlp_monomorphisms
        ((anodyneExtensions_kanReplacementUnit X).rlp_pre (Q := Q)))
  have h : f ≫ kanReplacementUnit.app B = kanReplacementUnit.app A ≫ kanReplacement.map f :=
    kanReplacementUnit.naturality f
  have square := congrArg (fun k ↦ T.map ((pre k).app Q)) h
  simp only [pre_map, NatTrans.comp_app, Functor.map_comp] at square
  rw [← CategoryTheory.isIso_iff_bijective, ← CategoryTheory.isIso_iff_bijective,
    ← isIso_comp_left_iff (T.map ((pre (kanReplacementUnit.app B)).app Q)), square,
    isIso_comp_right_iff]

/-- Kan replacement inverts a map in the homotopy category exactly when
the map between its Kan replacements is a categorical equivalence. -/
theorem isIso_toKanHomotopyCategory_map_iff_categoricalEquivalences_kanReplacement_map
    {A B : SSet.{u}} (f : A ⟶ B) :
    IsIso (toKanHomotopyCategory.map f) ↔ categoricalEquivalences (kanReplacement.map f) := by
  let : (kanReplacement.obj A).KanComplex := kanComplex_kanReplacement A
  let : (kanReplacement.obj B).KanComplex := kanComplex_kanReplacement B
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := replacementClassObj A) (Y := replacementClassObj B) (kanReplacement.map f)).trans
      (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).symm

/-- A map of arbitrary simplicial sets becomes invertible in the Kan homotopy
category exactly when all Kan targets see a bijection on function-space classes. -/
theorem isIso_toKanHomotopyCategory_map_iff_kanTests {A B : SSet.{u}} (f : A ⟶ B) :
    IsIso (toKanHomotopyCategory.map f) ↔ ∀ (Q : SSet.{u}) [Q.KanComplex],
      Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((pre f).app Q)) := by
  let : (kanReplacement.obj A).KanComplex := kanComplex_kanReplacement A
  let : (kanReplacement.obj B).KanComplex := kanComplex_kanReplacement B
  rw [isIso_toKanHomotopyCategory_map_iff_categoricalEquivalences_kanReplacement_map]
  constructor
  · intro hf Q _
    exact (kanRestriction_iff_replacement f Q).mpr (hf Q)
  · intro hf
    have test (Q : SSet.{u}) [Q.KanComplex] :=
      (kanRestriction_iff_replacement f Q).mp (hf Q)
    exact (categoricalEquivalences_iff_exists_inverse _).mpr
      (exists_inverse_of_pre_surjective_injective _
        (test (kanReplacement.obj A)).surjective (test (kanReplacement.obj B)).injective)

/-- Every categorical equivalence, including one between nonfibrant sources
and targets, is inverted by the functor to the Kan homotopy category. -/
theorem isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    {A B : SSet.{u}} {f : A ⟶ B} (hf : categoricalEquivalences f) :
    IsIso (toKanHomotopyCategory.map f) :=
  (isIso_toKanHomotopyCategory_map_iff_kanTests f).mpr fun Q _ ↦ hf Q

/-- For a map from a quasicategory into a Kan complex, the additional
requirement for categorical equivalence is that the source be Kan. -/
theorem categoricalEquivalences_iff_kanComplex_and_isIso
    {A B : SSet.{u}} [A.Quasicategory] [B.KanComplex] (f : A ⟶ B) :
    categoricalEquivalences f ↔ A.KanComplex ∧ IsIso (toKanHomotopyCategory.map f) := by
  constructor
  · intro hf
    exact ⟨(kanComplex_iff_of_categoricalEquivalences hf).mpr inferInstance,
      isIso_toKanHomotopyCategory_map_of_categoricalEquivalences hf⟩
  · rintro ⟨hA, hf⟩
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).mpr
      ((isIso_toKanHomotopyCategory_map_iff_of_kan f).mp hf)

/-- The anodyne Kan replacement unit of a quasicategory is a categorical
equivalence precisely for Kan complexes. -/
theorem categoricalEquivalences_kanReplacementUnit_iff (A : SSet.{u}) [A.Quasicategory] :
    categoricalEquivalences (kanReplacementUnit.app A) ↔ A.KanComplex := by
  let : (kanReplacement.obj A).KanComplex := kanComplex_kanReplacement A
  rw [categoricalEquivalences_iff_kanComplex_and_isIso (A := A)]
  exact and_iff_left (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (anodyneExtensions_kanReplacementUnit A))

end LeanFormalizations.Quasicategories
