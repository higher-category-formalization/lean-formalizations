module

public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.Cofinality
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Fibrations of actual simplicial section spaces

The strict mapping object is `Map_C` of Cisinski, *Higher Categories
and Homotopical Algebra*, [§4.1.12](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=157).
The right/Kan fibration calculation uses the product lemma (§3.4.3)
and the Kan-fibration and Kan-fiber facts (§§3.5.5–6). This is
infrastructure for the preservation of trivial fibrations used in §4.1.16.
The pullback and the lifting statements are about coefficient
postcomposition on the original sections over the same base.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.PostcomposeFibration

open SSet

/-- The actual section-space postcomposition is the base change of
cotensoring q. No inner-base section identification is involved. -/
theorem isPullback_sectionSpacePostcompose
    {T E B C : SSet.{u}} (pE : E ⟶ C) (pB : B ⟶ C)
    (q : E ⟶ B) (h : q ≫ pB = pE) (g : T ⟶ C) :
    IsPullback (sectionSpacePostcompose pE pB q h g)
      (pullback.fst ((ihom T).map pE) (functionSpaceDiagramPoint g))
      (pullback.fst ((ihom T).map pB) (functionSpaceDiagramPoint g))
      ((ihom T).map q) := by
  let PE := (ihom T).map pE
  let PB := (ihom T).map pB
  let Q := (ihom T).map q
  let v := functionSpaceDiagramPoint g
  let a := sectionSpacePostcompose pE pB q h g
  change IsPullback a (pullback.fst PE v) (pullback.fst PB v) Q
  have h₁ : a ≫ pullback.fst PB v = pullback.fst PE v ≫ Q :=
    pullback.lift_fst _ _ _
  have h₂ : a ≫ pullback.snd PB v = pullback.snd PE v :=
    pullback.lift_snd _ _ _
  have e : Q ≫ PB = PE := by
    dsimp only [Q, PB, PE]
    rw [← Functor.map_comp, h]
  have outer : IsPullback (a ≫ pullback.snd PB v) (pullback.fst PE v) v (Q ≫ PB) := by
    rw [h₂, e]
    exact (IsPullback.of_hasPullback PE v).flip
  exact outer.of_right h₁ (IsPullback.of_hasPullback PB v).flip

/-- Both comparison legs for #2063 are the literal ones. -/
theorem sectionSpacePostcompose_fst
    {T E B C : SSet.{u}} (pE : E ⟶ C) (pB : B ⟶ C)
    (q : E ⟶ B) (h : q ≫ pB = pE) (g : T ⟶ C) :
    sectionSpacePostcompose pE pB q h g ≫
        pullback.fst ((ihom T).map pB) (functionSpaceDiagramPoint g) =
      pullback.fst ((ihom T).map pE) (functionSpaceDiagramPoint g) ≫ (ihom T).map q :=
  pullback.lift_fst _ _ _

/-- The map leaves the chosen-diagram projection unchanged. -/
theorem sectionSpacePostcompose_snd
    {T E B C : SSet.{u}} (pE : E ⟶ C) (pB : B ⟶ C)
    (q : E ⟶ B) (h : q ≫ pB = pE) (g : T ⟶ C) :
    sectionSpacePostcompose pE pB q h g ≫
        pullback.snd ((ihom T).map pB) (functionSpaceDiagramPoint g) =
      pullback.snd ((ihom T).map pE) (functionSpaceDiagramPoint g) :=
  pullback.lift_snd _ _ _

private theorem rightFibrations_ihom_map {E B : SSet.{u}} (T : SSet.{u})
    (q : E ⟶ B) (hq : rightFibrations q) : rightFibrations ((ihom T).map q) := by
  rintro _ _ _ @⟨n, k, hk⟩
  let j := (horn.{u} (n + 1) k).ι
  let i := initial.to T
  let : Mono i := inferInstanceAs (Mono (initial.to T))
  have hj : rightAnodyneExtensions j := fun _ _ p hp ↦
    hp _ (rightHornInclusions.intro k hk)
  apply ((ihom.adjunction T).hasLiftingProperty_iff j q).1
  exact rightAnodyneExtensions_cartesianPushoutProduct hj
    (.ofIsInitialLeft (curriedTensor _) i j initialIsInitial) _ hq

/-- Postcomposition on the actual section spaces is a right fibration when the
coefficient-change map is a right fibration. -/
theorem rightFibrations_sectionSpacePostcompose
    {T E B C : SSet.{u}} (pE : E ⟶ C) (pB : B ⟶ C)
    (q : E ⟶ B) (h : q ≫ pB = pE) (g : T ⟶ C) (hq : rightFibrations q) :
    rightFibrations (sectionSpacePostcompose pE pB q h g) :=
  rightFibrations.of_isPullback (isPullback_sectionSpacePostcompose pE pB q h g).flip
    (rightFibrations_ihom_map T q hq)

/-- If the target family is itself right-fibrant, its section space is Kan and
postcomposition is a Kan fibration. -/
theorem fibration_sectionSpacePostcompose
    {T E B C : SSet.{u}} (pE : E ⟶ C) (pB : B ⟶ C)
    (q : E ⟶ B) (h : q ≫ pB = pE) (g : T ⟶ C)
    (hq : rightFibrations q) (hpB : rightFibrations pB) :
    Fibration (sectionSpacePostcompose pE pB q h g) := by
  let : KanComplex (sectionSpace pB g) := kanComplex_sectionSpace_right hpB g
  exact fibration_of_rightFibrations_of_kanComplex _
    (rightFibrations_sectionSpacePostcompose pE pB q h g hq)

/-- Postcomposition on the actual section spaces preserves lifting against
all monomorphisms. This is the trivial-fibration input to the proof of
[Cisinski 4.1.16, p. 142](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=158). -/
theorem rlp_monomorphisms_sectionSpacePostcompose
    {T E B C : SSet.{u}} (pE : E ⟶ C) (pB : B ⟶ C)
    (q : E ⟶ B) (h : q ≫ pB = pE) (g : T ⟶ C)
    (hq : (monomorphisms SSet.{u}).rlp q) :
    (monomorphisms SSet.{u}).rlp (sectionSpacePostcompose pE pB q h g) := by
  apply (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_sectionSpacePostcompose pE pB q h g).flip
  intro U V i hi
  have : Mono i := hi
  have hm : Mono ((tensorLeft T).map i) :=
    (CartesianMonoidalCategory.preservesMonomorphisms_tensorLeft T).preserves i
  exact ((ihom.adjunction T).hasLiftingProperty_iff i q).1 (hq _ hm)

end LeanFormalizations.Quasicategories.PostcomposeFibration
