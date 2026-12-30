/-
Copyright (c) 2026 HCF contributors. All rights reserved.
Released under MIT OR Apache-2.0 as described in the file LICENSE.
-/
module

import RiehlVerity.InfinityCosmos.AbsoluteLiftingCospanEquivalence
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory Bicategory
open LeanFormalizations.InfinityCosmos.AbsoluteLifting
open LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction

universe u v w

noncomputable section

section Arbitrary

variable {K : Type u} [Bicategory.{w,v} K] {A A' B B' C C' : K}
    (a : Bicategory.Equivalence A A') (b : Bicategory.Equivalence B B')
    (c : Bicategory.Equivalence C C')
    {f : B ⟶ A} {g : C ⟶ A} {f' : B' ⟶ A'} {g' : C' ⟶ A'}
    (φ : b.hom ≫ f' ≅ f ≫ a.hom) (ψ : c.hom ≫ g' ≅ g ≫ a.hom)

-- The diagonal is the actual composite using both outside equivalences.
example (r : C ⟶ B) (ε : r ≫ f ⟶ g) :
    (transportCospanRightLift a b c φ ψ r ε).lift = (c.inv ≫ r) ≫ b.hom :=
  transportCospanRightLift_lift a b c φ ψ r ε

-- The specified transported cell is absolute at arbitrary probes.
example (r : C ⟶ B) (ε : r ≫ f ⟶ g)
    (H : RightLift.IsAbsKan (RightLift.mk r ε)) :
    RightLift.IsAbsKan (transportCospanRightLift a b c φ ψ r ε) :=
  isAbsKan_transportCospanRightLift a b c φ ψ r ε H

example :
    (∃ (r : C ⟶ B) (ε : r ≫ f ⟶ g), Nonempty (RightLift.IsAbsKan (RightLift.mk r ε))) ↔
    (∃ (r : C' ⟶ B') (ε : r ≫ f' ⟶ g'), Nonempty (RightLift.IsAbsKan (RightLift.mk r ε))) :=
  existsAbsoluteRightLift_iff_of_cospanEquivalence a b c φ ψ

end Arbitrary

section DiscreteBool

private abbrev Q := Cat.of (Discrete Bool)

private def notEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

private abbrev swapCat : CategoryTheory.Equivalence (Discrete Bool) (Discrete Bool) := Discrete.equivalence notEquiv

private def swap : Bicategory.Equivalence Q Q :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := swapCat.functor.toCatHom) (g := swapCat.inverse.toCatHom)
    (Cat.Hom.isoMk swapCat.unitIso) (Cat.Hom.isoMk swapCat.counitIso)

private def constant (b : Bool) : Q ⟶ Q :=
  (Discrete.functor (fun _ : Bool ↦ Discrete.mk b)).toCatHom

private def idSquare : swap.hom ≫ 𝟙 Q ≅ (𝟙 Q) ≫ swap.hom :=
  ρ_ swap.hom ≪≫ (λ_ swap.hom).symm

-- These are genuine natural isomorphisms: swapping an output constant
-- agrees with changing the constant's value, even after swapping the input.
private def constSquare (b : Bool) :
    swap.hom ≫ constant (!b) ≅ constant b ≫ swap.hom :=
  Cat.Hom.isoMk (F := (swap.hom ≫ constant (!b)).toFunctor)
    (G := (constant b ≫ swap.hom).toFunctor) (Discrete.natIso (fun _ ↦ Iso.refl _))

-- The identity adjunction supplies a specific absolute right lift of
-- the nonidentity constant through the identity, preserving the vertex.
private abbrev original := (RightLift.mk (𝟙 Q) (Bicategory.Adjunction.id Q).counit).whisker
  (constant false)

private abbrev originalCell :=
  transportRight (Iso.refl (original.lift)) (Iso.refl (𝟙 Q))
    (ρ_ (constant false)) original.counit

private theorem originalAbsolute :
    Nonempty (RightLift.IsAbsKan (RightLift.mk original.lift originalCell)) :=
  (isAbsKan_transportRight_iff (Iso.refl original.lift) (Iso.refl (𝟙 Q))
    (ρ_ (constant false)) original.counit).mpr
    ⟨restrictRight (isAbsoluteRightKanLift (Bicategory.Adjunction.id Q)) (constant false)⟩

private abbrev HasLift (f g : Q ⟶ Q) : Prop :=
  ∃ (r : Q ⟶ Q) (ε : r ≫ f ⟶ g), Nonempty (RightLift.IsAbsKan (RightLift.mk r ε))

-- The base positive example really has a witness.
private theorem positive : HasLift (𝟙 Q) (constant false) :=
  ⟨original.lift, originalCell, originalAbsolute⟩

-- Transport along the three nonidentity equivalences in the original diagram.
example : HasLift (𝟙 Q) (constant true) :=
  (existsAbsoluteRightLift_iff_of_cospanEquivalence swap swap swap
    idSquare (constSquare false)).mp positive

-- The three chosen equivalences are nonidentity and the diagonal moves.
example : (swap.hom.toFunctor.obj (Discrete.mk false)).as = true ∧
    (swap.inv.toFunctor.obj (Discrete.mk true)).as = false := ⟨rfl, rfl⟩

example :
    (original.lift.toFunctor.obj (Discrete.mk false)).as = false ∧
    ((transportCospanRightLift swap swap swap idSquare (constSquare false)
      original.lift originalCell).lift.toFunctor.obj (Discrete.mk false)).as = true := by
  refine ⟨rfl, ?_⟩
  rewrite [transportCospanRightLift_lift]
  rfl

-- Changing both cospan legs does not manufacture an absolute lift.
-- The old triangle has no 2-cell at the displayed vertex at all.
private theorem noLift (b : Bool) : ¬ HasLift (constant b) (constant (!b)) := by
  rintro ⟨_, ε, _⟩
  have he : b = !b := Discrete.eq_of_hom (ε.toNatTrans.app (Discrete.mk false))
  cases b
  · exact Bool.false_ne_true he
  · exact (by decide : true ≠ false) he

example : ¬ HasLift (constant false) (constant true) := noLift false

-- The reverse implication must reflect the no-lift case in the new cospan.
-- Here the same three swap equivalences carry both nonidentity legs.
example : ¬ HasLift (constant true) (constant false) := by
  intro H
  exact noLift false
    ((existsAbsoluteRightLift_iff_of_cospanEquivalence swap swap swap
      (constSquare false) (constSquare true)).mpr H)

end DiscreteBool

section NonisomorphicCospans

private abbrev OneVertex := Cat.of (Codiscrete Unit)
private abbrev TwoVertices := Cat.of (Codiscrete Bool)

private def duplicateVertex : Bicategory.Equivalence OneVertex TwoVertices :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := (Codiscrete.functor (fun _ : Codiscrete Unit ↦ false)).toCatHom)
    (g := (Codiscrete.functor (fun _ : Codiscrete Bool ↦ ())).toCatHom)
    (Cat.Hom.isoMk Codiscrete.natIso) (Cat.Hom.isoMk Codiscrete.natIso)

-- An isomorphism in Cat would have to be bijective on objects.
example : ¬ Nonempty (OneVertex ≅ TwoVertices) := by
  rintro ⟨i⟩
  have atFalse := congrArg (fun F : TwoVertices ⟶ TwoVertices ↦ F.toFunctor.obj (Codiscrete.mk false))
    i.inv_hom_id
  have atTrue := congrArg (fun F : TwoVertices ⟶ TwoVertices ↦ F.toFunctor.obj (Codiscrete.mk true))
    i.inv_hom_id
  have sameInverse : i.inv.toFunctor.obj (Codiscrete.mk false) =
      i.inv.toFunctor.obj (Codiscrete.mk true) := by
    apply Codiscrete.ext
    exact Subsingleton.elim _ _
  change i.hom.toFunctor.obj (i.inv.toFunctor.obj (Codiscrete.mk false)) = _ at atFalse
  change i.hom.toFunctor.obj (i.inv.toFunctor.obj (Codiscrete.mk true)) = _ at atTrue
  exact Bool.false_ne_true (congrArg Codiscrete.as
    (atFalse.symm.trans ((congrArg i.hom.toFunctor.obj sameInverse).trans atTrue)))

private def trueLeg : TwoVertices ⟶ TwoVertices :=
  (Codiscrete.functor (fun _ : Codiscrete Bool ↦ true)).toCatHom

private def square (leg : TwoVertices ⟶ TwoVertices) :
    duplicateVertex.hom ≫ leg ≅ (𝟙 OneVertex) ≫ duplicateVertex.hom :=
  Cat.Hom.isoMk Codiscrete.natIso

private abbrev moved := transportCospanRightLift duplicateVertex duplicateVertex duplicateVertex
  (square (𝟙 TwoVertices)) (square trueLeg) (𝟙 OneVertex)
  (Bicategory.Adjunction.id OneVertex).counit

example : RightLift.IsAbsKan moved :=
  isAbsKan_transportCospanRightLift duplicateVertex duplicateVertex duplicateVertex
    (square (𝟙 TwoVertices)) (square trueLeg) (𝟙 OneVertex)
    (Bicategory.Adjunction.id OneVertex).counit
    (isAbsoluteRightKanLift (Bicategory.Adjunction.id OneVertex))

-- The actual counit runs between different objects at this vertex.
example : (moved.lift ≫ 𝟙 TwoVertices).toFunctor.obj (Codiscrete.mk true) = Codiscrete.mk false ∧
    trueLeg.toFunctor.obj (Codiscrete.mk true) = Codiscrete.mk true := by
  refine ⟨?_, rfl⟩
  dsimp only [moved]
  rewrite [transportCospanRightLift_lift]
  rfl

example : moved.counit.toNatTrans.app (Codiscrete.mk true) =
    (Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)).hom := rfl

end NonisomorphicCospans

end
