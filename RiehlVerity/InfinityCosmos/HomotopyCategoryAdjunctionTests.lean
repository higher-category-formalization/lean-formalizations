module

import RiehlVerity.InfinityCosmos.HomotopyCategoryAdjunction
import RiehlVerity.InfinityCosmos.FixedCounitEquivalence
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos

/-!
# Descent tests at the actual terminal object

Check the literal simplicial maps, the ordinary adjunction and the
composite with the prescribed-counit construction.
-/

open CategoryTheory Enriched Limits SimplicialCategory Bicategory

universe u v

namespace LeanFormalizations.InfinityCosmos.HomotopyCategoryAdjunctionTests

open HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B : C}
    (K : InfinityCosmos C) (X : C) {f : A ⟶ B} {g : B ⟶ A}

example (a : Bicategory.Adjunction (ofHom f) (ofHom g)) :
    CategoryTheory.Adjunction (SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} X).map f))
      (SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} X).map g)) :=
  homotopyCategoryAdjunction K X a

example (e : Bicategory.Equivalence (of A) (of B)) :
    letI : HasConicalTerminal SSet.{v} C := K.terminal
    let F : A ⟶ B := e.hom
    let G : B ⟶ A := e.inv
    let E := descendAdjointEquivalence K e
    E.functor = SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} (⊤_ C)).map F) ∧
    E.inverse = SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} (⊤_ C)).map G) :=
  ⟨rfl, rfl⟩

example (η : 𝟙 (of A) ≅ ofHom f ≫ ofHom g) (ε : ofHom g ≫ ofHom f ≅ 𝟙 (of B))
    (y : underlyingHomotopyCategory K B) :
    let e := MinimalAdjunction.adjointEquivalenceWithCounit η ε
    let T := terminalProbe K
    let z := (homComparisonInverse T B).obj y
    (homComparisonInverse T B).map ((descendAdjointEquivalence K e).counit.app y) =
      (homComparisonInversePostcompIso K T f).inv.app ((onHomotopyCategory T g).obj y) ≫
        (postcomp (of T) (ofHom f)).map ((homComparisonInversePostcompIso K T g).inv.app y) ≫
        ((α_ z (ofHom g) (ofHom f)).hom ≫ z ◁ ε.hom ≫ (ρ_ z).hom) := by
  intro e T z
  exact homotopyCategoryAdjunction_counit (f := f) (g := g) K T e.adj y

example (Q : SSet.QCat.{v}) :
    CategoryTheory.Equivalence (underlyingHomotopyCategory quasicategoryInfinityCosmos Q)
      (underlyingHomotopyCategory quasicategoryInfinityCosmos Q) :=
  descendAdjointEquivalence quasicategoryInfinityCosmos (Bicategory.Equivalence.id (of Q))

end

end LeanFormalizations.InfinityCosmos.HomotopyCategoryAdjunctionTests
