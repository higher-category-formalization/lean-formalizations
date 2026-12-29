module

import RiehlVerity.InfinityCosmos.AdjointPreservesElements
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-! Both actual image-element composites, and the walking-arrow
adjoint triple showing the opposite ends are not interchangeable. -/

open CategoryTheory CategoryTheory.Bicategory LeanFormalizations.CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

universe w v u

section Generic

variable {B : Type u} [Bicategory.{w, v} B]
  {a b t : B} {terminalA : a ⟶ t} {terminalB : b ⟶ t}
  {l : a ⟶ b} {r : b ⟶ a} {i : t ⟶ a} {j : t ⟶ b}

example [Subsingleton (b ⟶ t)] (adj : l ⊣ r) (ai : i ⊣ terminalA) :
    i ≫ l ⊣ terminalB :=
  initialElement_mapLeftAdjoint adj ai

example [Subsingleton (a ⟶ t)] (adj : l ⊣ r) (aj : terminalB ⊣ j) :
    terminalA ⊣ j ≫ r :=
  terminalElement_mapRightAdjoint adj aj

example [Subsingleton (b ⟶ t)] (adj : l ⊣ r)
    (hi : Nonempty (i ⊣ terminalA)) : Nonempty (i ≫ l ⊣ terminalB) :=
  isInitialElement_mapLeftAdjoint adj hi

example [Subsingleton (a ⟶ t)] (adj : l ⊣ r)
    (hj : Nonempty (terminalB ⊣ j)) : Nonempty (terminalA ⊣ j ≫ r) :=
  isTerminalElement_mapRightAdjoint adj hj

end Generic

namespace Moving

-- The actual terminal category Fin 1 and the walking arrow Fin 2.
private theorem finiteHomUnique {n : ℕ} {x y : Fin n}
    (m k : x ⟶ y) : m = k := Subsingleton.elim _ _

private instance terminalHomSubsingleton (n : ℕ) :
    Subsingleton (Cat.of (Fin n) ⟶ Cat.of (Fin 1)) where
  allEq F G := by
    apply Cat.ext
    exact CategoryTheory.Functor.ext (F := F.toFunctor) (G := G.toFunctor)
      (fun x => (Fin.eq_zero (F.toFunctor.obj x)).trans
        (Fin.eq_zero (G.toFunctor.obj x)).symm)
      (fun _ _ _ => @finiteHomUnique 1 _ _ _ _)

private abbrev bottomChoice : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj 0

private abbrev topChoice : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj (Fin.last 1)

private abbrev collapse : Fin 2 ⥤ Fin 1 :=
  (Functor.const (Fin 2)).obj 0

private def lowerUnit : 𝟭 (Fin 1) ≅ bottomChoice ⋙ collapse :=
  NatIso.ofComponents (fun x => eqToIso (Fin.eq_zero x))
    (by intro _ _ _; exact Subsingleton.elim _ _)

private def lowerCounit : collapse ⋙ bottomChoice ⟶ 𝟭 (Fin 2) where
  app x := homOfLE (Fin.zero_le x)
  naturality := by intro _ _ _; exact Subsingleton.elim _ _

private def lowerAdj : Bicategory.Adjunction bottomChoice.toCatHom collapse.toCatHom where
  unit := (Cat.Hom.isoMk lowerUnit).hom
  counit := Cat.Hom₂.ofNatTrans lowerCounit
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 2 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 1 _ _ _ _))

private def upperUnit : 𝟭 (Fin 2) ⟶ collapse ⋙ topChoice where
  app x := homOfLE (Fin.le_last x)
  naturality := by intro _ _ _; exact Subsingleton.elim _ _

private def upperCounit : topChoice ⋙ collapse ≅ 𝟭 (Fin 1) :=
  NatIso.ofComponents (fun x => eqToIso (Fin.eq_zero x).symm)
    (by intro _ _ _; exact Subsingleton.elim _ _)

private def upperAdj : Bicategory.Adjunction collapse.toCatHom topChoice.toCatHom where
  unit := Cat.Hom₂.ofNatTrans upperUnit
  counit := (Cat.Hom.isoMk upperCounit).hom
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 1 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 2 _ _ _ _))

-- The initial and terminal element of the one-object category is
-- its identity. The actual image arrows land at different ends.
example : 𝟙 (Cat.of (Fin 1)) ≫ bottomChoice.toCatHom ⊣ collapse.toCatHom :=
  initialElement_mapLeftAdjoint lowerAdj (Bicategory.Adjunction.id (Cat.of (Fin 1)))

example : collapse.toCatHom ⊣ 𝟙 (Cat.of (Fin 1)) ≫ topChoice.toCatHom :=
  terminalElement_mapRightAdjoint upperAdj (Bicategory.Adjunction.id (Cat.of (Fin 1)))

example : ((𝟙 (Cat.of (Fin 1)) ≫ bottomChoice.toCatHom).toFunctor.obj (0 : Fin 1)) =
    (0 : Fin 2) := rfl

example : ((𝟙 (Cat.of (Fin 1)) ≫ topChoice.toCatHom).toFunctor.obj (0 : Fin 1)) =
    Fin.last 1 := rfl

-- A top initial element would have a counit component 1 → 0.
example : ¬ Nonempty (topChoice.toCatHom ⊣ collapse.toCatHom) := by
  rintro ⟨adj⟩
  have hle : Fin.last 1 ≤ (0 : Fin 2) :=
    @leOfHom (Fin 2) _ (Fin.last 1) 0 (adj.counit.toNatTrans.app (0 : Fin 2))
  exact (by decide : ¬ Fin.last 1 ≤ (0 : Fin 2)) hle

-- A bottom terminal element would have a unit component 1 → 0.
example : ¬ Nonempty (collapse.toCatHom ⊣ bottomChoice.toCatHom) := by
  rintro ⟨adj⟩
  have hle : Fin.last 1 ≤ (0 : Fin 2) :=
    @leOfHom (Fin 2) _ (Fin.last 1) 0 (adj.unit.toNatTrans.app (Fin.last 1))
  exact (by decide : ¬ Fin.last 1 ≤ (0 : Fin 2)) hle

end Moving

end
