module

import RiehlVerity.InfinityCosmos.BasedElements
import all RiehlVerity.InfinityCosmos.CommaPointCriterionTests
import all RiehlVerity.InfinityCosmos.EligibleAdjunctionRepresentativesTests

open CategoryTheory Limits SimplicialCategory Bicategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.BasedElementsTests

open HomotopyTwoCategory BasedElements

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    {T A : D} (hT : IsTerminal T)

/-- The arrow representatives expose all four endpoints. -/
theorem endpoints (i : of T ⟶ of A) (h : IsZeroElement hT i) :
    let κ := (K.cotensor Δ[1] A).genericArrow
    let z := ofHom (hT.from A) ≫ i
    ∃ ρ ξ : of A ⟶ of (K.cotensor Δ[1] A).obj,
      (Arrow.mk (ρ ◁ κ)).left = z ∧ (Arrow.mk (ρ ◁ κ)).right = 𝟙 (of A) ∧
      (Arrow.mk (ξ ◁ κ)).left = 𝟙 (of A) ∧ (Arrow.mk (ξ ◁ κ)).right = z := by
  obtain ⟨ε, η, he, hn⟩ := (zero_iff K hT i).mp h
  obtain ⟨_, _, ρ, ξ, _, _, u, v⟩ := families K hT i ε η
  exact ⟨ρ, ξ, congrArg Arrow.left u, congrArg Arrow.right u,
    congrArg Arrow.left v, congrArg Arrow.right v⟩

/-- Based elements can themselves be presented by based elements. -/
theorem twice (t : T ⟶ A) (ht : IsTerminalElement hT (ofHom t)) :
    ∃ z : T ⟶ comma K t (𝟙 A), z ≫ commaP1 K t (𝟙 A) = t ∧
      IsRepresentableEquivalence (commaP1 K z (𝟙 _)) ∧
      ∃ w : T ⟶ comma K z (𝟙 _), w ≫ commaP1 K z (𝟙 _) = z ∧ IsZeroElement hT (ofHom w) := by
  obtain ⟨z, hz, _, h⟩ := based K hT t ht
  obtain ⟨_, he, w, hw, e, _⟩ := presentation K hT z h
  exact ⟨z, hz, he, w, e, hw⟩

theorem terminal : IsPointed hT T := by
  refine ⟨𝟙 (of T), ?_⟩
  unfold IsZeroElement IsInitialElement IsTerminalElement
  rw [hT.hom_ext (hT.from T) (𝟙 T)]
  exact ⟨⟨Bicategory.Adjunction.id _⟩, ⟨Bicategory.Adjunction.id _⟩⟩

open EligibleAdjunctionRepresentativesTests

/-- The initial and terminal vertices of the walking arrow cannot be replaced by a common one. -/
theorem walking : ¬ IsPointed CommaPointCriterionTests.pt interval := by
  rintro ⟨i, ⟨a⟩, ⟨b⟩⟩
  apply noReverse
  have e : pick y ≫ p ≫ i = pick x ≫ p ≫ i := by
    rw [← Category.assoc, ← Category.assoc,
      EligibleAdjunctionRepresentativesTests.unique (pick y ≫ p),
      EligibleAdjunctionRepresentativesTests.unique (pick x ≫ p)]
  exact (ρ_ (pick y)).inv ≫ (pick y ◁ b.unit) ≫ eqToHom e ≫ (pick x ◁ a.counit) ≫ (ρ_ (pick x)).hom

end LeanFormalizations.InfinityCosmos.BasedElementsTests
