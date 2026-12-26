module

import LeanFormalizations.InfinityCosmos.CounitTriangleChoices
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Right triangles at a fixed unit and its coherent nerve image

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.CounitTriangleChoicesTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open CounitChoices HomotopicalAlgebra MorphismProperty Limits
open scoped SSet.modelCategoryQuillen

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V


variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

private theorem loc (U V : QCat.{0}) : categoricalEquivalences (E.map U V) :=
  coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence U V

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "V" => SimplicialCategory.homEquiv'
variable (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E

theorem fibers :
    Fibration (counit f g η) ∧ Fibration (counit Ff Fg η') ∧
    (∃ j : rightSpace f g η ε ⟶ obj f g η,
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (counit f g η) (Transpose.vertex ε)) ∧
    (∃ j : rightSpace Ff Fg η' ε' ⟶ obj Ff Fg η',
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (counit Ff Fg η') (Transpose.vertex ε')) ∧
    HasSimplicialHomotopyInverse (rightMap f g η ε E) := by
  obtain ⟨j, _, hj⟩ := CounitChoices.fiber f g η ε
  obtain ⟨i, _, hi⟩ := CounitChoices.fiber Ff Fg η' ε'
  exact ⟨fibration_counit _ _ _, fibration_counit _ _ _, ⟨j, hj⟩, ⟨i, hi⟩,
    hasSimplicialHomotopyInverse_rightMap f g η ε E (loc Y X)⟩

theorem both_models (a : RightFiller f g η ε) (b : LeftFiller f g η ε) :
    (monomorphisms SSet).rlp (terminal.from (obj f g η)) ∧
    (monomorphisms SSet).rlp (terminal.from (obj Ff Fg η')) := by
  obtain ⟨adj, u, _⟩ := (exists_adjunction_iff f g η ε).mpr ⟨b, a⟩
  let a' := (rightVertexEquiv Ff Fg η' ε').symm
    ((rightMap f g η ε E).app _ (rightVertexEquiv f g η ε a))
  let b' := (leftVertexEquiv Ff Fg η' ε').symm
    ((leftMap f g η ε E).app _ (leftVertexEquiv f g η ε b))
  obtain ⟨adj', u', _⟩ := (exists_adjunction_iff Ff Fg η' ε').mpr ⟨b', a'⟩
  exact ⟨contractible f g η ⟨adj, u⟩, contractible Ff Fg η' ⟨adj', u'⟩⟩

theorem read_back {T : SSet.{0}} (x : T ⟶ obj f g η) :
    ∃! y : T ⟶ obj f g η, y ≫ counit f g η = x ≫ counit f g η ∧
      MonoidalClosed.uncurry (y ≫ triangle f g η) = MonoidalClosed.uncurry (x ≫ triangle f g η) :=
  (diagrams f g η _ _).mpr (faces_of_map f g η x)

theorem parameters (h : ∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η)
    {T U : SSet.{0}} (i : T ⟶ U) [Mono i] (x : T ⟶ obj f g η) :
    ∃ y : U ⟶ obj f g η, ∃ e : U ⟶ (eligibleCounitRepresentatives f g : SSet),
      i ≫ y = x ∧ e ≫ (eligibleCounitRepresentatives f g).ι = y ≫ counit f g η := by
  have := contractible f g η h i (monomorphisms.infer_property i)
  have sq : CommSq x i (terminal.from _) (terminal.from U) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨l, hl⟩ := eligible f g η h
  exact ⟨sq.lift, sq.lift ≫ l, sq.fac_left, by rw [Category.assoc, hl]⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    (monomorphisms SSet).rlp (terminal.from (obj i i (Identity.unit A))) ∧
    (monomorphisms SSet).rlp (terminal.from
      (obj (imageArrow E i) (imageArrow E i) (imageUnit i i (Identity.unit A) E))) := by
  obtain ⟨a, b, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact both_models i i _ _ a b

end

end LeanFormalizations.CounitTriangleChoicesTests
