module

import LeanFormalizations.InfinityCosmos.SelectedPathTransport
import LeanFormalizations.InfinityCosmos.RowZeroRepresentativeLifts
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

/-! Test the span for the coherent nerve and both relative lifts for native row zero. -/


open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.SelectedPathTransportTests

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
    (ht : t ≫ unit Ff Fg = 𝟙 _) (x : U _⦋0⦌)
    (y : (eligibleCounitRepresentatives f g : SSet) _⦋0⦌) :
    ∃ (T : SSet.{0}) (p : T ⟶ cylinderMappingFiber ((s ≫ toCounit f g).app _ x) y)
      (q : T ⟶ cylinderMappingFiber ((k ≫ t ≫ toCounit Ff Fg).app _ x) ((r).app _ y)),
      (monomorphisms SSet).rlp p ∧ HasSimplicialHomotopyInverse q := by
  obtain ⟨_, _, _, H⟩ := selected_transport E f g
    (loc X X) (loc X Y) (loc Y X) (loc Y Y) s t hs ht
  obtain ⟨_, _, hp, hq, _⟩ := H x y
  exact ⟨_, _, _, hp, hq⟩

end

private def Relative {A B : SSet.{0}} (p : A ⟶ B) : Prop :=
  ∀ {K L : SSet.{0}} (j : K ⟶ L) [Mono j] (u : K ⟶ A) (v : L ⟶ B),
    u ≫ p = j ≫ v → ∃ w : L ⟶ A, j ≫ w = u ∧ w ≫ p = v

private theorem relative {A B : SSet.{0}} (p : A ⟶ B)
    (h : (monomorphisms SSet).rlp p) : Relative p := by
  intro K L j hj u v e
  have := h j hj
  have sq : CommSq u j p v := ⟨e⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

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
    (ht : t ≫ unit Ff Fg = 𝟙 _) (x : U _⦋0⦌)
    (y : (eligibleCounitRepresentatives a b : SSet) _⦋0⦌) :
    ∃ (T : SSet.{0}) (p : T ⟶ cylinderMappingFiber ((s ≫ toCounit a b).app _ x) y)
      (q : T ⟶ cylinderMappingFiber ((k ≫ t ≫ toCounit Ff Fg).app _ x) ((r).app _ y)),
      Relative p ∧ Relative q := by
  obtain ⟨_, _, _, H⟩ := selected_transport F a b
    (e P P) (e P Q) (e Q P) (e Q Q) s t hs ht
  obtain ⟨_, _, hp, _, hq⟩ := H x y
  exact ⟨_, _, _, relative _ hp, relative _ (hq (rowZero_representative_lifts a b).2.1)⟩

end

end

end LeanFormalizations.SelectedPathTransportTests
