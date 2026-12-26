module

import LeanFormalizations.CategoryTheory.InitialElementInvariance
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-! Actual moving initial elements: comparison and repleteness, with literal
transported cells, distinct isomorphic initial elements, and a noninitial
element of a walking arrow. -/

open CategoryTheory CategoryTheory.Bicategory LeanFormalizations.CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

universe w v u

section Generic

variable {B : Type u} [Bicategory.{w, v} B]
  {a t : B} {terminal : a ⟶ t} {i j : t ⟶ a}

example (ai : i ⊣ terminal) (aj : j ⊣ terminal) :
    conjugateIsoEquiv aj ai (initialElementComparison ai aj) = Iso.refl terminal :=
  initialElementComparison_conjugate ai aj

example (ai : i ⊣ terminal) (e : i ≅ j) :
    (transportInitialElement ai e).unit = ai.unit ≫ e.hom ▷ terminal ∧
      (transportInitialElement ai e).counit = terminal ◁ e.inv ≫ ai.counit :=
  ⟨rfl, rfl⟩

example (hi : Nonempty (i ⊣ terminal)) (hj : Nonempty (j ⊣ terminal)) :
    Nonempty (i ≅ j) :=
  initialElements_nonemptyIso hi hj

example (e : i ≅ j) :
    (¬ Nonempty (i ⊣ terminal)) ↔ (¬ Nonempty (j ⊣ terminal)) :=
  not_congr (initialElement_iff_ofIso e)

end Generic

namespace Moving

-- The two different initial objects of the contractible groupoid on Fin 2.
private abbrev C₁ := Codiscrete (Fin 1)
private abbrev C₂ := Codiscrete (Fin 2)

private abbrev pick (k : Fin 2) : C₁ ⥤ C₂ :=
  Codiscrete.functor (fun _ => k)

private abbrev forget : C₂ ⥤ C₁ :=
  Codiscrete.functor (fun _ => 0)

private theorem codiscreteHomUnique {n : ℕ} {x y : Codiscrete (Fin n)}
    (m k : x ⟶ y) : m = k := Subsingleton.elim _ _

private def firstAdj : Bicategory.Adjunction (pick 0).toCatHom forget.toCatHom where
  unit := Cat.Hom₂.ofNatTrans Codiscrete.natTrans
  counit := Cat.Hom₂.ofNatTrans Codiscrete.natTrans
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @codiscreteHomUnique 2 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @codiscreteHomUnique 1 _ _ _ _))

private def pickIso : (pick 0).toCatHom ≅ (pick 1).toCatHom :=
  Cat.Hom.isoMk Codiscrete.natIso

example : (pick 0).toCatHom ≠ (pick 1).toCatHom := by
  intro h
  have hval : (0 : Fin 2) = 1 :=
    congrArg (fun F : Cat.of C₁ ⟶ Cat.of C₂ =>
      (F.toFunctor.obj (Codiscrete.mk 0)).as) h
  exact (by decide : (0 : Fin 2) ≠ 1) hval

example : Nonempty ((pick 1).toCatHom ⊣ forget.toCatHom) :=
  (initialElement_iff_ofIso pickIso).mp ⟨firstAdj⟩

example : (pick 0).toCatHom ≅ (pick 1).toCatHom :=
  initialElementComparison firstAdj (transportInitialElement firstAdj pickIso)

-- Top of the walking arrow Fin 2 is not initial. Its proposed counit at
-- the bottom would require an actual arrow 1 → 0.
private abbrev topPoint : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj (Fin.last 1)

private abbrev collapse : Fin 2 ⥤ Fin 1 :=
  (Functor.const (Fin 2)).obj 0

example : ¬ Nonempty (topPoint.toCatHom ⊣ collapse.toCatHom) := by
  rintro ⟨adj⟩
  have hle : Fin.last 1 ≤ (0 : Fin 2) :=
    @leOfHom (Fin 2) _ (Fin.last 1) 0 (adj.counit.toNatTrans.app (0 : Fin 2))
  exact (by decide : ¬ Fin.last 1 ≤ (0 : Fin 2)) hle

end Moving

end
