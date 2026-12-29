module

import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Fin.Basic

/-!
# Riehl--Verity B.1.7: the three notions of sameness in a 2-category

A stock consumer for the object-level raw inverse-isomorphism presentation,
1-cell-level invertible 2-cells, and equality of parallel 2-cells. Actual
Cat controls distinguish equivalence from equality, then isomorphism from
equality, and finally distinct parallel 2-cells with common boundaries.
-/

open CategoryTheory Bicategory

noncomputable section

namespace RVB17SamenessFidelity

universe u v w

section Generic

variable {D : Type u} [Bicategory.{w,v} D]

/-- At the object level the existence of inverse cells with invertible
unit-like and counit-like 2-cells is precisely existence of an equivalence.
The adjointification is only for this existence statement: it need not
preserve both of the original supplied comparison cells. -/
private theorem equivalence_iff_raw (a b : D) :
    Nonempty (Bicategory.Equivalence a b) ↔
      ∃ (f : a ⟶ b) (g : b ⟶ a),
        Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  · rintro ⟨f, g, ⟨η⟩, ⟨ε⟩⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩

/-- At the 1-cell level a hom-category isomorphism is an actual invertible
2-cell, not merely equality of 1-cells. -/
private theorem oneCellIso_iff_invertible {a b : D} (f g : a ⟶ b) :
    Nonempty (f ≅ g) ↔ ∃ α : f ⟶ g, IsIso α := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom, e.isIso_hom⟩
  · rintro ⟨α, h⟩
    let : IsIso α := h
    exact ⟨asIso α⟩

end Generic

namespace Moving

private abbrev Tiny : Cat.{0,0} := Cat.of (Codiscrete (Fin 1))
private abbrev Pair : Cat.{0,0} := Cat.of (Codiscrete Bool)

private abbrev first : Tiny ⟶ Pair :=
  ((Functor.const (Codiscrete (Fin 1))).obj (Codiscrete.mk false)).toCatHom

private abbrev second : Tiny ⟶ Pair :=
  ((Functor.const (Codiscrete (Fin 1))).obj (Codiscrete.mk true)).toCatHom

private abbrev back : Pair ⟶ Tiny :=
  ((Functor.const (Codiscrete Bool)).obj (Codiscrete.mk (0 : Fin 1))).toCatHom

private def rawUnit : 𝟙 Tiny ≅ first ≫ back :=
  Cat.Hom.isoMk (Codiscrete.natIso
    (F := (𝟙 Tiny : Tiny ⟶ Tiny).toFunctor)
    (G := (first ≫ back).toFunctor))

private def rawCounit : back ≫ first ≅ 𝟙 Pair :=
  Cat.Hom.isoMk (Codiscrete.natIso
    (F := (back ≫ first).toFunctor)
    (G := (𝟙 Pair : Pair ⟶ Pair).toFunctor))

private theorem actualObjectEquivalence : Nonempty (Bicategory.Equivalence Tiny Pair) :=
  (equivalence_iff_raw Tiny Pair).mpr
    ⟨first, back, ⟨rawUnit⟩, ⟨rawCounit⟩⟩

private theorem actualObjectsDifferent : Tiny ≠ Pair := by
  intro e
  have ht : Subsingleton (Codiscrete (Fin 1)) :=
    ⟨fun x y => codiscreteEquiv.injective
      ((Fin.eq_zero x.as).trans (Fin.eq_zero y.as).symm)⟩
  have hc : Codiscrete (Fin 1) = Codiscrete Bool :=
    congrArg (fun C : Cat.{0,0} => (C : Type)) e
  have hp : Subsingleton (Codiscrete Bool) := hc ▸ ht
  have he : Codiscrete.mk false = Codiscrete.mk true :=
    @Subsingleton.elim (Codiscrete Bool) hp _ _
  exact Bool.false_ne_true (congrArg Codiscrete.as he)

private def actualOneCellIso : first ≅ second :=
  Cat.Hom.isoMk (Codiscrete.natIso
    (F := first.toFunctor) (G := second.toFunctor))

private theorem actualOneCellsDifferent : first ≠ second := by
  intro e
  have h := congrArg (fun F : Tiny ⟶ Pair =>
    (F.toFunctor.obj (Codiscrete.mk (0 : Fin 1))).as) e
  change false = true at h
  cases h

/-! Two actual parallel 2-cells with common boundary in Cat. Into the
one-object category of the additive natural-number monoid (multiplicative
notation), a constant functor admits both the identity transformation
(component 0) and the transformation whose component is 1. Their equality
would force the actual equality 0 = 1. -/

private abbrev CountMon := Multiplicative ℕ
private abbrev Counter : Cat.{0,0} := Cat.of (SingleObj CountMon)

private abbrev countFunctor : Tiny ⟶ Counter :=
  ((Functor.const (Codiscrete (Fin 1))).obj (Quiver.SingleObj.star CountMon)).toCatHom

private def stepNat : countFunctor.toFunctor ⟶ countFunctor.toFunctor where
  app _ := Multiplicative.ofAdd (1 : ℕ)
  naturality := by
    intro _ _ _
    change (Multiplicative.ofAdd (1 : ℕ) : CountMon) * 1 =
      1 * (Multiplicative.ofAdd (1 : ℕ) : CountMon)
    simp

private def stepCell : countFunctor ⟶ countFunctor :=
  Cat.Hom₂.ofNatTrans stepNat

private theorem actualParallelTwoCellsDifferent :
    (𝟙 countFunctor : countFunctor ⟶ countFunctor) ≠ stepCell := by
  intro e
  have h := congrArg (fun τ : countFunctor ⟶ countFunctor =>
    Multiplicative.toAdd (τ.toNatTrans.app (Codiscrete.mk (0 : Fin 1)))) e
  change (0 : ℕ) = 1 at h
  exact Nat.zero_ne_one h

private theorem actualThreeLevels :
    Nonempty (Bicategory.Equivalence Tiny Pair) ∧ Tiny ≠ Pair ∧
      Nonempty (first ≅ second) ∧ first ≠ second ∧
      (𝟙 countFunctor : countFunctor ⟶ countFunctor) ≠ stepCell :=
  ⟨actualObjectEquivalence, actualObjectsDifferent, ⟨actualOneCellIso⟩,
    actualOneCellsDifferent, actualParallelTwoCellsDifferent⟩

end Moving

#check @Bicategory.Equivalence
#check @Bicategory.Equivalence.mkOfAdjointifyCounit
#check @Iso
#check @Eq
#check @equivalence_iff_raw
#check @oneCellIso_iff_invertible
#check @Moving.actualThreeLevels

#print axioms CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit
#print axioms equivalence_iff_raw
#print axioms oneCellIso_iff_invertible
#print axioms Moving.actualObjectEquivalence
#print axioms Moving.actualObjectsDifferent
#print axioms Moving.actualOneCellIso
#print axioms Moving.actualOneCellsDifferent
#print axioms Moving.actualParallelTwoCellsDifferent
#print axioms Moving.actualThreeLevels

end RVB17SamenessFidelity
