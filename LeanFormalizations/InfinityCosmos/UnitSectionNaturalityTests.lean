module

import LeanFormalizations.InfinityCosmos.UnitSectionNaturality
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Naturality of the chosen counits in both directions

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.UnitSectionNaturalityTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open UnitChoices HomotopicalAlgebra MorphismProperty Limits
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

open CartesianMonoidalCategory (lift)

section
local notation "k" => eligibleUnitRepresentativesMap E f g (loc X X) (loc X Y) (loc Y X) (loc Y Y)
local notation "r" => eligibleCounitRepresentativesMap E f g (loc X X) (loc X Y) (loc Y X) (loc Y Y)
local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g

theorem coherentNerve (s : U ⟶ obj f g) (hs : s ≫ unit f g = 𝟙 _)
    (t : (eligibleUnitRepresentatives Ff Fg : SSet) ⟶ obj Ff Fg)
    (ht : t ≫ unit Ff Fg = 𝟙 _) :
    ∃ H : U ⊗ coherentIso ⟶ (eligibleCounitRepresentatives Ff Fg : SSet),
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = (s ≫ toCounit f g) ≫ r ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = k ≫ t ≫ toCounit Ff Fg := by
  obtain ⟨H, _, _, _, a₀, a₁⟩ := section_comparison E f g
    (loc X X) (loc X Y) (loc Y X) (loc Y Y) s t hs ht
  exact ⟨H ≫ toCounit Ff Fg, a₀, a₁⟩

theorem lifts :
    (monomorphisms SSet).rlp (terminal.from (sectionSpace (unit f g) (𝟙 _))) ∧
    (monomorphisms SSet).rlp (terminal.from (sectionSpace (unit Ff Fg) k)) :=
  ⟨contractible_sections _ _ _, contractible_sections _ _ _⟩

end

section
variable {P Q : CompleteSegalSpace.{0}} (a : of P ⟶ of Q) (b : of Q ⟶ of P)
local notation "F" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "k" => eligibleUnitRepresentativesMap F a b (e P P) (e P Q) (e Q P) (e Q Q)
local notation "r" => eligibleCounitRepresentativesMap F a b (e P P) (e P Q) (e Q P) (e Q Q)
local notation "U" => (eligibleUnitRepresentatives a b : SSet)
local notation "Ff" => imageArrow F a
local notation "Fg" => imageArrow F b

theorem rowZero (s : U ⟶ obj a b) (hs : s ≫ unit a b = 𝟙 _)
    (t : (eligibleUnitRepresentatives Ff Fg : SSet) ⟶ obj Ff Fg)
    (ht : t ≫ unit Ff Fg = 𝟙 _) :
    ∃ H : U ⊗ coherentIso ⟶ (eligibleCounitRepresentatives Ff Fg : SSet),
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = (s ≫ toCounit a b) ≫ r ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = k ≫ t ≫ toCounit Ff Fg := by
  obtain ⟨H, _, _, _, a₀, a₁⟩ := section_comparison F a b
    (e P P) (e P Q) (e Q P) (e Q Q) s t hs ht
  exact ⟨H ≫ toCounit Ff Fg, a₀, a₁⟩

end

end

end LeanFormalizations.UnitSectionNaturalityTests
