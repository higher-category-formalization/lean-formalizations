module

import LeanFormalizations.InfinityCosmos.StrictCatEnrichment
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

open CategoryTheory Bicategory
open LeanFormalizations.InfinityCosmos.StrictCatEnrichment
open LeanFormalizations.InfinityCosmos.StrictCatEnrichment.AsCatEnriched

universe u' v' w'

noncomputable section

section
variable {K : Type u'} [Bicategory.{w',v'} K] [Bicategory.Strict K]
    {a b c : K} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g')

example : EnrichedCategory Cat.{w',v'} (AsCatEnriched K) := inferInstance

example : horizontalCell η θ = η ▷ g ≫ f' ◁ θ := horizontalCell_eq η θ

example : roundTripHom f ≫ roundTripHom g = roundTripHom (f ≫ g) :=
  roundTrip_comp f g

example : HEq (@Bicategory.whiskerLeft (CatEnriched (AsCatEnriched K))
      (CatEnriched.instBicategory (C := AsCatEnriched K))
      (roundTripObj a) (roundTripObj b) (roundTripObj c)
      (roundTripHom f) (roundTripHom g) (roundTripHom g') (roundTripCell θ))
    (roundTripCell (f ◁ θ)) :=
  roundTrip_whiskerLeft f θ

example : HEq (@Bicategory.whiskerRight (CatEnriched (AsCatEnriched K))
      (CatEnriched.instBicategory (C := AsCatEnriched K))
      (roundTripObj a) (roundTripObj b) (roundTripObj c)
      (roundTripHom f) (roundTripHom f') (roundTripCell η) (roundTripHom g))
    (roundTripCell (η ▷ g)) :=
  roundTrip_whiskerRight η g

end

section
variable {D : Type u'} [EnrichedCategory Cat.{w',v'} D] (a b c : CatEnriched D)

example : (horizontalFunctor a b c).toCatHom = eComp Cat a b c :=
  catEnriched_comp a b c

example : ((Functor.const Cat.chosenTerminal.{w',v'}).obj (𝟙 a)).toCatHom =
    eId Cat a := catEnriched_id a
end

private abbrev P := Cat.of (Fin 1)
private abbrev Q := Cat.of (Fin 2)
private abbrev F₀ : Fin 1 ⥤ Fin 2 := (Functor.const (Fin 1)).obj (0 : Fin 2)
private abbrev F₁ : Fin 1 ⥤ Fin 2 := (Functor.const (Fin 1)).obj (1 : Fin 2)
private abbrev G₀ : Fin 2 ⥤ Fin 2 := (Functor.const (Fin 2)).obj (0 : Fin 2)
private abbrev G₁ : Fin 2 ⥤ Fin 2 := 𝟭 (Fin 2)
private abbrev f₀ : P ⟶ Q := F₀.toCatHom
private abbrev f₁ : P ⟶ Q := F₁.toCatHom
private abbrev g₀ : Q ⟶ Q := G₀.toCatHom
private abbrev g₁ : Q ⟶ Q := G₁.toCatHom

private def ηNat : F₀ ⟶ F₁ where
  app _ := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
  naturality := by
    intro x y m
    exact @Subsingleton.elim ((0 : Fin 2) ⟶ (1 : Fin 2)) inferInstance _ _

private def θNat : G₀ ⟶ G₁ where
  app x := homOfLE (Fin.zero_le x)
  naturality := by
    intro x y m
    exact @Subsingleton.elim ((0 : Fin 2) ⟶ y) inferInstance _ _

private abbrev η₀ : f₀ ⟶ f₁ := ηNat.toCatHom₂
private abbrev θ₀ : g₀ ⟶ g₁ := θNat.toCatHom₂

-- Actual enriched composition operates on both of the original cells.
example :
    (eComp Cat.{0,0} (show AsCatEnriched (Cat.{0,0}) from P)
      (show AsCatEnriched (Cat.{0,0}) from Q)
      (show AsCatEnriched (Cat.{0,0}) from Q)).toFunctor.map
      (X := (f₀, g₀)) (Y := (f₁, g₁)) (η₀, θ₀) =
    horizontalCell η₀ θ₀ := rfl

example : (horizontalCell η₀ θ₀).toNatTrans.app (0 : Fin 1) =
    homOfLE (show (0 : Fin 2) ≤ 1 by decide) :=
  @Subsingleton.elim ((0 : Fin 2) ⟶ (1 : Fin 2)) inferInstance _ _

-- The reconstructed horizontal 2-cell is noninvertible, not an
-- independently chosen identity. Its inverse would be 1→0.
example : ¬ IsIso (roundTripCell (K := Cat.{0,0}) (horizontalCell η₀ θ₀)) := by
  intro h
  obtain ⟨β, _, _⟩ := h.out
  change f₁ ≫ g₁ ⟶ f₀ ≫ g₀ at β
  have bad : (1 : Fin 2) ⟶ (0 : Fin 2) := β.toNatTrans.app (0 : Fin 1)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom bad)

#print axioms horizontalFunctor
#print axioms horizontalCell
#print axioms horizontalCell_eq
#print axioms id_horizontalCell_heq
#print axioms horizontalCell_id_heq
#print axioms horizontalCell_assoc_heq
#print axioms AsCatEnriched
#print axioms AsCatEnriched.strictEnrichedCategory
#print axioms roundTripObj
#print axioms roundTripHom
#print axioms roundTripCell
#print axioms roundTrip_id
#print axioms roundTrip_comp
#print axioms roundTrip_cell_id
#print axioms roundTrip_cell_comp
#print axioms roundTrip_whiskerLeft
#print axioms roundTrip_whiskerRight
#print axioms catEnriched_horizontalCell
#print axioms catEnriched_comp
#print axioms catEnriched_id
