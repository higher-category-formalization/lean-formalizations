module

import LeanFormalizations.CategoryTheory.InverseDegree
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-! Ordinary-import regression for the literal inverse-category degree functor:
generic identity transport and strict descent; actual descending opposite-poset
arrow and natural-number monoid obstruction. -/

open CategoryTheory Opposite
open LeanFormalizations.CategoryTheory.InverseDegree

namespace LeanFormalizations.CategoryTheory.InverseDegreeTests

universe u v

section GenericClient

variable {I : Type u} [Category.{v} I]

example {a b : I} (f : a ⟶ b) :
    IdentityArrow f ↔ ∃ h : a = b, f = eqToHom h := Iff.rfl

example (deg : I ⥤ ℕᵒᵖ) :
    ReflectsIdentities deg ↔
      ∀ ⦃a b : I⦄ (f : a ⟶ b), IdentityArrow (deg.map f) →
        IdentityArrow f := Iff.rfl

example : IsInverseCategory I ↔ ∃ deg : I ⥤ ℕᵒᵖ, ReflectsIdentities deg :=
  Iff.rfl

example {n m : ℕᵒᵖ} (f : n ⟶ m) :
    IdentityArrow f ↔ n = m :=
  degreeIdentity_iff f

example (deg : I ⥤ ℕᵒᵖ) :
    ReflectsIdentities deg ↔
      ∀ ⦃a b : I⦄ (f : a ⟶ b), ¬ IdentityArrow f →
        (deg.obj b).unop < (deg.obj a).unop :=
  reflectsIdentities_iff_strictDrop deg

example : IsInverseCategory I ↔
    ∃ deg : I ⥤ ℕᵒᵖ, ∀ ⦃a b : I⦄ (f : a ⟶ b), ¬ IdentityArrow f →
      (deg.obj b).unop < (deg.obj a).unop :=
  isInverseCategory_iff_strictDrop

example (deg : I ⥤ ℕᵒᵖ) (hd : ReflectsIdentities deg)
    {a : I} (f : a ⟶ a) : f = 𝟙 a :=
  endomorphism_eq_id deg hd f

end GenericClient

namespace Moving

/-- The actual opposite natural-number category, not the underlying type
with the wrong orientation. -/
private abbrev omegaDegree : ℕᵒᵖ ⥤ ℕᵒᵖ := 𝟭 (ℕᵒᵖ)

private theorem omegaDegree_reflects : ReflectsIdentities omegaDegree := by
  intro a b f hf
  exact hf

private theorem omegaInverse : IsInverseCategory (ℕᵒᵖ) :=
  ⟨omegaDegree, omegaDegree_reflects⟩

/-- Actual descending arrow 2 → 0 in the opposite poset. -/
private def descending : op (2 : ℕ) ⟶ op (0 : ℕ) :=
  (homOfLE (show (0 : ℕ) ≤ 2 by decide)).op

private theorem descending_not_identity : ¬ IdentityArrow descending := by
  rintro ⟨he, _⟩
  have he' : (2 : ℕ) = 0 := congrArg Opposite.unop he
  exact Nat.succ_ne_zero 1 he'

private theorem actualStrictDrop :
    (omegaDegree.obj (op (0 : ℕ))).unop <
      (omegaDegree.obj (op (2 : ℕ))).unop :=
  (reflectsIdentities_iff_strictDrop omegaDegree).1 omegaDegree_reflects
    descending descending_not_identity

private theorem actualPositiveIdentity :
    IdentityArrow (𝟙 (op (2 : ℕ))) :=
  ⟨rfl, rfl⟩

/-- SingleObj of the additive natural-number monoid has a genuine
nonidentity loop, hence every proposed degree functor fails. -/
private abbrev CountMon := Multiplicative ℕ

private abbrev node : SingleObj CountMon := Quiver.SingleObj.star CountMon

private def step : node ⟶ node :=
  (show CountMon from Multiplicative.ofAdd (1 : ℕ))

private theorem notInverseCounter : ¬ IsInverseCategory (SingleObj CountMon) := by
  rintro ⟨d, hd⟩
  have e := endomorphism_eq_id d hd step
  have he := congrArg (fun f : node ⟶ node =>
    Multiplicative.toAdd (show CountMon from f)) e
  change (1 : ℕ) = 0 at he
  exact Nat.succ_ne_zero 0 he

end Moving

#check @Moving.omegaInverse
#check @Moving.actualStrictDrop
#check @Moving.notInverseCounter

#print axioms Moving.omegaDegree_reflects
#print axioms Moving.omegaInverse
#print axioms Moving.descending_not_identity
#print axioms Moving.actualStrictDrop
#print axioms Moving.actualPositiveIdentity
#print axioms Moving.notInverseCounter

end LeanFormalizations.CategoryTheory.InverseDegreeTests
