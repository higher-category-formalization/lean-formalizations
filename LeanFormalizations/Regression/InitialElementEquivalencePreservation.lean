module

import LeanFormalizations.CategoryTheory.InitialElementEquivalencePreservation
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-! The given equivalence preserves actual initial elements in both
directions, not arbitrary replacement objects or arbitrary functors. -/

open CategoryTheory CategoryTheory.Bicategory LeanFormalizations.CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

universe w v u

section Generic

variable {B : Type u} [Bicategory.{w, v} B]
  {a b t : B} {terminalA : a ⟶ t} {terminalB : b ⟶ t}
  {i : t ⟶ a} {j : t ⟶ b} [Subsingleton (a ⟶ t)] [Subsingleton (b ⟶ t)]

example (e : Bicategory.Equivalence a b) (ai : i ⊣ terminalA) :
    i ≫ e.hom ⊣ terminalB :=
  initialImageAdjunction e ai

example (e : Bicategory.Equivalence a b) (aj : j ⊣ terminalB) :
    j ≫ e.inv ⊣ terminalA :=
  initialInverseImageAdjunction e aj

example (e : Bicategory.Equivalence a b) (ai : i ⊣ terminalA) (aj : j ⊣ terminalB) :
    (i ≫ e.hom ≅ j) × (j ≫ e.inv ≅ i) :=
  (initialImageComparison e ai aj, initialInverseImageComparison e ai aj)

example {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (¬ ∃ i : t ⟶ a, Nonempty (i ⊣ terminalA)) ↔
      (¬ ∃ j : t ⟶ b, Nonempty (j ⊣ terminalB)) :=
  not_congr (hasInitialElement_iff_rawEquivalence η ε)

end Generic

namespace Moving

-- Two different codiscrete categories, with a chosen equivalence not
-- given by a bijection of object sets. Their terminal arrows are strict.
private abbrev C₁ := Codiscrete (Fin 1)
private abbrev C₂ := Codiscrete (Fin 2)
private abbrev C₃ := Codiscrete (Fin 3)

private theorem oneObjUnique (x y : C₁) : x = y := by
  cases x with
  | mk x =>
    cases y with
    | mk y => exact congrArg Codiscrete.mk ((Fin.eq_zero x).trans (Fin.eq_zero y).symm)

private theorem codiscreteHomUnique {n : ℕ} {x y : Codiscrete (Fin n)}
    (m k : x ⟶ y) : m = k := Subsingleton.elim _ _

private instance terminalHomSubsingleton (n : ℕ) :
    Subsingleton (Cat.of (Codiscrete (Fin n)) ⟶ Cat.of C₁) where
  allEq F G := by
    apply Cat.ext
    exact Functor.ext (fun x => oneObjUnique _ _) (fun _ _ _ => @codiscreteHomUnique 1 _ _ _ _)

private abbrev terminal₂ : C₂ ⥤ C₁ :=
  Codiscrete.functor (fun _ => 0)

private abbrev terminal₃ : C₃ ⥤ C₁ :=
  Codiscrete.functor (fun _ => 0)

private abbrev pick₂ : C₁ ⥤ C₂ :=
  Codiscrete.functor (fun _ => 0)

private abbrev pick₃ : C₁ ⥤ C₃ :=
  Codiscrete.functor (fun _ => 1)

private abbrev F₂₃ : C₂ ⥤ C₃ :=
  Codiscrete.functor (fun _ => 2)

private abbrev G₃₂ : C₃ ⥤ C₂ :=
  Codiscrete.functor (fun _ => 1)

private def eqUnit : 𝟙 (Cat.of C₂) ≅ F₂₃.toCatHom ≫ G₃₂.toCatHom :=
  Cat.Hom.isoMk (Codiscrete.natIso : 𝟭 C₂ ≅ F₂₃ ⋙ G₃₂)

private def eqCounit : G₃₂.toCatHom ≫ F₂₃.toCatHom ≅ 𝟙 (Cat.of C₃) :=
  Cat.Hom.isoMk (Codiscrete.natIso : G₃₂ ⋙ F₂₃ ≅ 𝟭 C₃)

private def equiv₂₃ : Bicategory.Equivalence (Cat.of C₂) (Cat.of C₃) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit eqUnit eqCounit

private def adj₂ : Bicategory.Adjunction pick₂.toCatHom terminal₂.toCatHom where
  unit := Cat.Hom₂.ofNatTrans Codiscrete.natTrans
  counit := Cat.Hom₂.ofNatTrans Codiscrete.natTrans
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @codiscreteHomUnique 2 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @codiscreteHomUnique 1 _ _ _ _))

private def adj₃ : Bicategory.Adjunction pick₃.toCatHom terminal₃.toCatHom where
  unit := Cat.Hom₂.ofNatTrans Codiscrete.natTrans
  counit := Cat.Hom₂.ofNatTrans Codiscrete.natTrans
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @codiscreteHomUnique 3 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @codiscreteHomUnique 1 _ _ _ _))

example : pick₂.toCatHom ≫ F₂₃.toCatHom ⊣ terminal₃.toCatHom :=
  initialImageAdjunction equiv₂₃ adj₂

example : pick₃.toCatHom ≫ G₃₂.toCatHom ⊣ terminal₂.toCatHom :=
  initialInverseImageAdjunction equiv₂₃ adj₃

example : pick₂.toCatHom ≫ F₂₃.toCatHom ≅ pick₃.toCatHom :=
  initialImageComparison equiv₂₃ adj₂ adj₃

example : pick₂.toCatHom ≫ F₂₃.toCatHom ≠ pick₃.toCatHom := by
  intro h
  have heq : (2 : Fin 3) = 1 :=
    congrArg (fun H : Cat.of C₁ ⟶ Cat.of C₃ =>
      (H.toFunctor.obj (Codiscrete.mk 0)).as) h
  exact (by decide : (2 : Fin 3) ≠ 1) heq

-- An arbitrary functor from the one-object category need not send its
-- initial point to an initial point. Top of the walking arrow is not initial.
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
