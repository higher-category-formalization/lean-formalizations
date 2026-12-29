module

import RiehlVerity.InfinityCosmos.InvertibleCounit
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

open CategoryTheory Bicategory SimplicialCategory SSet MonoidalClosed
open scoped Simplicial

namespace LeanFormalizations.InvertibleCounitTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open FixedCounitFiber

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance qc (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance css (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

local notation "V" => SimplicialCategory.homEquiv'

section

private abbrev Erow := rowZeroCosmologicalFunctor.{0}.enriched
local notation "F" => Erow

variable {X Y : CompleteSegalSpace.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "ε'" => imageCounit f g ε F

theorem row (hε : IsIso (edgeTwoCell ε)) (η : 𝟙 (of X) ⟶ f ≫ g)
    (hl : IsIso (η ▷ f)) (hr : IsIso (g ◁ η)) :
    ∃ m : obj f g ε ⟶ obj Ff Fg ε', HasSimplicialHomotopyInverse m ∧
      m ≫ unit Ff Fg ε' = unit f g ε ≫ unitMappingFiberMap F f g ∧
      uncurry (m ≫ triangle Ff Fg ε') = uncurry (triangle f g ε) ≫ (F).map Y X := by
  obtain ⟨m, ⟨hm, hinv⟩, _⟩ := InvertibleCounit.comparison f g ε F hε η hl hr
  exact ⟨m, hinv, hm⟩

end

section

private abbrev EnerveMapComparison := coherentNerveCosmologicalFunctor.{0}.enriched
local notation "F" => EnerveMapComparison

variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "ε'" => imageCounit f g ε F

theorem nerveMapComparison (hε : IsIso (edgeTwoCell ε)) (η : 𝟙 (of X) ⟶ f ≫ g)
    (hl : IsIso (η ▷ f)) (hr : IsIso (g ◁ η)) :
    ∃ m : obj f g ε ⟶ obj Ff Fg ε', HasSimplicialHomotopyInverse m ∧
      m ≫ unit Ff Fg ε' = unit f g ε ≫ unitMappingFiberMap F f g ∧
      uncurry (m ≫ triangle Ff Fg ε') = uncurry (triangle f g ε) ≫ (F).map Y X := by
  obtain ⟨m, ⟨hm, hinv⟩, _⟩ := InvertibleCounit.comparison f g ε F hε η hl hr
  exact ⟨m, hinv, hm⟩

end

private abbrev A := Cat.of PUnit.{1}
private abbrev B := Cat.of (Fin 2)
private def p : B ⟶ A := ((Functor.const _).obj PUnit.unit).toCatHom
private def s : A ⟶ B := ((Functor.const _).obj (1 : Fin 2)).toCatHom
private def hop (x : Fin 2) : x ⟶ (1 : Fin 2) := homOfLE (Fin.le_last x)

private theorem thin (x y : Fin 2) (a b : x ⟶ y) : a = b := Subsingleton.elim _ _

private def candidate : 𝟙 B ⟶ p ≫ s :=
  ⟨{ app := fun x ↦ hop x
     naturality := by
       intro x y h
       exact thin x 1 _ _ }⟩

theorem notIso : ¬ IsIso candidate := by
  intro h
  have back : (1 : Fin 2) ⟶ (0 : Fin 2) := (inv candidate).toNatTrans.app (0 : Fin 2)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom back)

theorem terminalSection : ∃ t : StrictRightAdjointRightInverse p, t.right = s := by
  apply InvertibleCounit.strict (show s ≫ p = 𝟙 A by rfl) candidate
  · have h : candidate ▷ p = eqToHom (show 𝟙 B ≫ p = (p ≫ s) ≫ p by rfl) := by
      apply Cat.Hom₂.ext
      ext x
      rfl
    rw [h]
    infer_instance
  · have h : s ◁ candidate = eqToHom (show s ≫ 𝟙 B = s ≫ p ≫ s by rfl) := by
      apply Cat.Hom₂.ext
      ext x
      exact thin 1 1 _ _
    rw [h]
    infer_instance

end

end LeanFormalizations.InvertibleCounitTests
