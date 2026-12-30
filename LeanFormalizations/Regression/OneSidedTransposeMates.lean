module

import LeanFormalizations.CategoryTheory.OneSidedTransposeMates
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-! Ordinary-import controls for both moving one-sided cells and for
the actual supplied unit's two identity mates, including a noniso unit. -/

open CategoryTheory CategoryTheory.Bicategory LeanFormalizations.CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

universe w v u

section Generic

variable {B : Type u} [Bicategory.{w, v} B]
  {a b z : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r)

example {x : z ⟶ a} {y : z ⟶ b} (σ : x ≫ l ⟶ y) :
    (λ_ x).inv ≫ mateEquiv (Adjunction.id z) adj (σ ≫ (λ_ y).inv) =
      adj.homEquiv₂ σ :=
  codomainTranspose_asMate adj σ

example {g : a ⟶ z} {h : b ⟶ z} (γ : r ≫ g ⟶ h) :
    (ρ_ g).hom ≫ adj.homEquiv₁.symm γ =
      (mateEquiv adj (Adjunction.id z)).symm (γ ≫ (ρ_ h).inv) :=
  domainTranspose_asMate_inverse adj γ

-- Changing the actual supplied cell moves the resulting transpose,
-- rather than allowing any independently chosen cell.
example {x : z ⟶ a} {y : z ⟶ b} (σ τ : x ≫ l ⟶ y) (hn : σ ≠ τ) :
    mateEquiv (Adjunction.id z) adj (σ ≫ (λ_ y).inv) ≠
      mateEquiv (Adjunction.id z) adj (τ ≫ (λ_ y).inv) := by
  intro h
  exact hn ((cancel_mono (λ_ y).inv).mp
    ((mateEquiv (Adjunction.id z) adj).injective h))

example :
    mateEquiv (Adjunction.id a) adj (𝟙 ((𝟙 a) ≫ l)) =
      (λ_ (𝟙 a)).hom ≫ adj.unit ∧
    mateEquiv adj (Adjunction.id a) ((ρ_ (𝟙 a)).hom ≫ adj.unit) =
      𝟙 (r ≫ 𝟙 a) :=
  ⟨unit_mate_identityLeft adj, unit_mate_identityRight adj⟩

end Generic

namespace Moving

private theorem finiteHomUnique {n : ℕ} {x y : Fin n}
    (m k : x ⟶ y) : m = k := Subsingleton.elim _ _

private abbrev collapse : Fin 2 ⥤ Fin 1 :=
  (Functor.const (Fin 2)).obj 0

private abbrev topChoice : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj (Fin.last 1)

private def finiteUnit : 𝟭 (Fin 2) ⟶ collapse ⋙ topChoice where
  app x := homOfLE (Fin.le_last x)
  naturality := by intro _ _ _; exact Subsingleton.elim _ _

private def finiteCounitIso : topChoice ⋙ collapse ≅ 𝟭 (Fin 1) :=
  NatIso.ofComponents (fun x => eqToIso (Fin.eq_zero x).symm)
    (by intro _ _ _; exact Subsingleton.elim _ _)

private def finiteAdj :
    Bicategory.Adjunction collapse.toCatHom topChoice.toCatHom where
  unit := Cat.Hom₂.ofNatTrans finiteUnit
  counit := (Cat.Hom.isoMk finiteCounitIso).hom
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 1 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 2 _ _ _ _))

-- The unit at 0 is the noninvertible arrow 0→1.
private theorem finiteUnitNotIso : ¬ IsIso finiteAdj.unit := by
  intro h
  let _ : IsIso finiteAdj.unit := h
  have hle : Fin.last 1 ≤ (0 : Fin 2) :=
    @leOfHom (Fin 2) _ (Fin.last 1) 0
      ((inv finiteAdj.unit).toNatTrans.app (0 : Fin 2))
  exact (by decide : ¬ Fin.last 1 ≤ (0 : Fin 2)) hle

example :
    ¬ IsIso (mateEquiv (Adjunction.id (Cat.of (Fin 2))) finiteAdj
      (𝟙 ((𝟙 (Cat.of (Fin 2))) ≫ collapse.toCatHom))) := by
  rw [unit_mate_identityLeft]
  exact fun h => finiteUnitNotIso ((isIso_comp_left_iff _ _).mp h)

example :
    mateEquiv finiteAdj (Adjunction.id (Cat.of (Fin 2)))
      ((ρ_ (𝟙 (Cat.of (Fin 2)))).hom ≫ finiteAdj.unit) =
        𝟙 (topChoice.toCatHom ≫ 𝟙 (Cat.of (Fin 2))) :=
  unit_mate_identityRight finiteAdj

end Moving

end
