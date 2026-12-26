module

import LeanFormalizations.InfinityCosmos.StrictUnitSections
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.StrictUnitSectionsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open UnitChoices HomotopicalAlgebra MorphismProperty Limits
open scoped SSet.modelCategoryQuillen

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V


variable {P Q : CompleteSegalSpace.{0}} (a : of P ⟶ of Q) (b : of Q ⟶ of P)
local notation "F" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "k" => eligibleUnitRepresentativesMap F a b (e P P) (e P Q) (e Q P) (e Q Q)
local notation "r" => eligibleCounitRepresentativesMap F a b (e P P) (e P Q) (e Q P) (e Q Q)
local notation "U" => (eligibleUnitRepresentatives a b : SSet)
local notation "Ff" => imageArrow F a
local notation "Fg" => imageArrow F b

local notation "M" => UnitChoices.image F a b (e P P) (e P Q) (e Q P) (e Q Q)

theorem relative {K L : SSet.{0}} (j : K ⟶ L) [Mono j]
    (x : K ⟶ obj a b) (y : L ⟶ obj Ff Fg) (z : L ⟶ U)
    (hx : x ≫ M = j ≫ y) (ha : x ≫ unit a b = j ≫ z) (hy : z ≫ k = y ≫ unit Ff Fg) :
    ∃ w : L ⟶ obj a b, j ≫ w = x ∧ w ≫ unit a b = z ∧ w ≫ M = y ∧
      MonoidalClosed.uncurry (w ≫ triangle a b) ≫ (F).map Q P =
        MonoidalClosed.uncurry (y ≫ triangle Ff Fg) := by
  obtain ⟨w, hj, he, hu⟩ := lift_over_unit F a b (e P P) (e P Q) (e Q P) (e Q Q)
    j x y z hx ha hy (rlp_monomorphisms_rowZeroNative_hom Q Q)
    (rlp_monomorphisms_rowZeroNative_hom Q P)
  refine ⟨w, hj, hu, he, ?_⟩
  rw [← he, Category.assoc, image_triangle,
    ← Category.assoc, MonoidalClosed.uncurry_natural_right]

theorem graph :
    ∃ (s : U ⟶ obj a b) (t : (eligibleUnitRepresentatives Ff Fg : SSet) ⟶ obj Ff Fg),
      s ≫ unit a b = 𝟙 _ ∧ t ≫ unit Ff Fg = 𝟙 _ ∧
      (s ≫ toCounit a b) ≫ r = k ≫ t ≫ toCounit Ff Fg ∧
      HasSimplicialHomotopyInverse (s ≫ toCounit a b) ∧
      HasSimplicialHomotopyInverse (t ≫ toCounit Ff Fg) := by
  obtain ⟨t, _, ht, _⟩ := exists_coherentSection_of_rlp_monomorphisms (trivial_unit Ff Fg)
  obtain ⟨s, hs, _, he, hi⟩ := rowZero_strict_section a b t ht
  exact ⟨s, t, hs, ht, he, hi, section_equivalence _ _ t ht⟩

local notation "i" => 𝟙 (of P)
local notation "v" => imageArrow F i
local notation "I" => UnitChoices.image F i i (e P P) (e P P) (e P P) (e P P)
local notation "J" => eligibleUnitRepresentativesMap F i i (e P P) (e P P) (e P P) (e P P)

theorem inhabited (t : (eligibleUnitRepresentatives v v : SSet) ⟶ obj v v)
    (ht : t ≫ unit v v = 𝟙 _) :
    ∃ x : Δ[0] ⟶ obj i i, x ≫ I = (x ≫ unit i i) ≫ J ≫ t := by
  obtain ⟨p, q, _⟩ := Identity.diagonal P (Edge.CompStruct.idCompId _)
  obtain ⟨adj, hu, _⟩ := (exists_adjunction_iff i i _ _).mpr ⟨q, p⟩
  let z : (eligibleUnitRepresentatives i i : SSet) _⦋0⦌ :=
    ⟨_, (mem_eligibleUnitRepresentatives_iff i i _).mpr ⟨adj, hu⟩⟩
  obtain ⟨s, hs, he, _⟩ := rowZero_strict_section i i t ht
  exact ⟨SSet.yonedaEquiv.symm z ≫ s, by
    rw [Category.assoc _ s (unit i i), hs, Category.comp_id, Category.assoc, he]⟩

end

end LeanFormalizations.StrictUnitSectionsTests
