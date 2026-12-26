module

import LeanFormalizations.CategoryTheory.RightAdjointEquivalenceInvariance
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-! Actual moving endpoint equivalences and specified square controls for
right-adjointness, including an explicit non-right-adjoint functor in Cat. -/

open CategoryTheory CategoryTheory.Bicategory LeanFormalizations.CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

universe w v u

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

example {a b : B} {l : a ⟶ b} {r r' : b ⟶ a}
    (adj : l ⊣ r) (i : r ≅ r') :
    (transportSpecifiedRightAdjunction adj i).unit = adj.unit ≫ l ◁ i.hom ∧
      (transportSpecifiedRightAdjunction adj i).counit = i.inv ▷ l ≫ adj.counit :=
  ⟨rfl, rfl⟩

variable {a a' b b' : B} {u : a ⟶ b} {u' : a' ⟶ b'}

example {f : b ⟶ a} (adj : f ⊣ u)
    (eA : Bicategory.Equivalence a' a) (eB : Bicategory.Equivalence b' b)
    (φ : eA.hom ≫ u ≅ u' ≫ eB.hom) :
    eB.hom ≫ (f ≫ eA.inv) ⊣ u' :=
  equivalentRightAdjunction adj eA eB φ

example {f' : b' ⟶ a'} (adj' : f' ⊣ u')
    (eA : Bicategory.Equivalence a' a) (eB : Bicategory.Equivalence b' b)
    (φ : eA.hom ≫ u ≅ u' ≫ eB.hom) :
    eB.inv ≫ (f' ≫ eA.hom) ⊣ u :=
  equivalentRightAdjunctionBack adj' eA eB φ

-- Independent raw inverse cells, and the actual moving square, can
-- transport nonexistence of a left adjoint in either direction.
example {k : a' ⟶ a} {k' : a ⟶ a'} {h : b' ⟶ b} {h' : b ⟶ b'}
    (ηk : 𝟙 a' ≅ k ≫ k') (εk : k' ≫ k ≅ 𝟙 a)
    (ηh : 𝟙 b' ≅ h ≫ h') (εh : h' ≫ h ≅ 𝟙 b)
    (φ : k ≫ u ≅ u' ≫ h) :
    (¬ IsRightAdjoint u) ↔ (¬ IsRightAdjoint u') :=
  not_congr (rightAdjoint_iff_rawEquivalentSquare ηk εk ηh εh φ)

end Generic

namespace Moving

-- Bottom inclusion Fin 1 → Fin 2, left adjoint to the collapse.
-- The counit at the top selects 0 → 1 and cannot be invertible.
private theorem finiteHomUnique {n : ℕ} {x y : Fin n}
    (m k : x ⟶ y) : m = k := Subsingleton.elim _ _

private abbrev bottomChoice : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj 0

private abbrev collapse : Fin 2 ⥤ Fin 1 :=
  (Functor.const (Fin 2)).obj 0

private def finiteUnitIso : 𝟭 (Fin 1) ≅ bottomChoice ⋙ collapse :=
  NatIso.ofComponents (fun x => eqToIso (Fin.eq_zero x))
    (by intro _ _ _; exact Subsingleton.elim _ _)

private def finiteCounit : collapse ⋙ bottomChoice ⟶ 𝟭 (Fin 2) where
  app x := homOfLE (Fin.zero_le x)
  naturality := by intro _ _ _; exact Subsingleton.elim _ _

private def lowerAdj : Bicategory.Adjunction bottomChoice.toCatHom collapse.toCatHom where
  unit := (Cat.Hom.isoMk finiteUnitIso).hom
  counit := Cat.Hom₂.ofNatTrans finiteCounit
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 2 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 1 _ _ _ _))

-- A left adjoint to the bottom inclusion would have a unit at the
-- top with component 1→0 in the walking arrow, which is impossible.
private theorem bottomNotRightAdjoint : ¬ IsRightAdjoint bottomChoice.toCatHom := by
  intro h
  rcases h.nonempty with ⟨L⟩
  have hle : Fin.last 1 ≤ (0 : Fin 2) :=
    @leOfHom (Fin 2) _ (Fin.last 1) 0 (L.adj.unit.toNatTrans.app (Fin.last 1))
  exact (by decide : ¬ Fin.last 1 ≤ (0 : Fin 2)) hle

-- Both equivalent endpoints may vary. These are exact positive and
-- negative supplied-square controls starting from actual finite categories.
example {A' B' : Cat.{0, 0}} {u' : A' ⟶ B'}
    (eA : Bicategory.Equivalence A' (Cat.of (Fin 2)))
    (eB : Bicategory.Equivalence B' (Cat.of (Fin 1)))
    (φ : eA.hom ≫ collapse.toCatHom ≅ u' ≫ eB.hom) :
    IsRightAdjoint u' :=
  (rightAdjoint_iff_equivalentSquare eA eB φ).mp (IsRightAdjoint.mk lowerAdj)

example {A' B' : Cat.{0, 0}} {u' : A' ⟶ B'}
    (eA : Bicategory.Equivalence A' (Cat.of (Fin 1)))
    (eB : Bicategory.Equivalence B' (Cat.of (Fin 2)))
    (φ : eA.hom ≫ bottomChoice.toCatHom ≅ u' ≫ eB.hom) :
    ¬ IsRightAdjoint u' :=
  fun h => bottomNotRightAdjoint ((rightAdjoint_iff_equivalentSquare eA eB φ).mpr h)

end Moving

end
