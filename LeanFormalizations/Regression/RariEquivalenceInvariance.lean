module

import LeanFormalizations.CategoryTheory.RariEquivalenceInvariance
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-! Ordinary-import controls for the original moving equivalence square,
including an actual noninvertible counit in the bicategory of categories. -/

open CategoryTheory CategoryTheory.Bicategory LeanFormalizations.CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

universe w v u

section Generic

variable {B : Type u} [Bicategory.{w, v} B]
  {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

-- The two raw equivalence witnesses and the actual moving square are
-- supplied independently; a failed counit transfers in both directions.
example {k : a ⟶ c} {k' : c ⟶ a} {h : b ⟶ d} {h' : d ⟶ b}
    (ηk : 𝟙 a ≅ k ≫ k') (εk : k' ≫ k ≅ 𝟙 c)
    (ηh : 𝟙 b ≅ h ≫ h') (εh : h' ≫ h ≅ 𝟙 d)
    (φ : k ≫ l₂ ≅ l₁ ≫ h) :
    (¬ IsIso adj₁.counit) ↔ (¬ IsIso adj₂.counit) :=
  not_congr (rariCounitIso_of_horizontalInverseData adj₁ adj₂ ηk εk ηh εh φ)

-- A supplied horizontal equivalence may itself move the base.
example (e : Bicategory.Equivalence a c) :
    IsIso (Bicategory.Adjunction.id c).counit :=
  (rariCounitIso_equivalentAdjunctions
    (Bicategory.Adjunction.id a) (Bicategory.Adjunction.id c) e e
      ((ρ_ e.hom) ≪≫ (λ_ e.hom).symm)).mp (by
    change IsIso (ρ_ (𝟙 a)).hom
    infer_instance)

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

private theorem lowerCounitNotIso : ¬ IsIso lowerAdj.counit := by
  intro h
  let _ : IsIso lowerAdj.counit := h
  have hle : Fin.last 1 ≤ (0 : Fin 2) :=
    @leOfHom (Fin 2) _ (Fin.last 1) 0
      ((inv lowerAdj.counit).toNatTrans.app (Fin.last 1))
  exact (by decide : ¬ Fin.last 1 ≤ (0 : Fin 2)) hle

-- The actual non-RARI adjunction remains non-RARI across the canonical
-- square with identity horizontal equivalences.
example : ¬ IsIso lowerAdj.counit := by
  intro h
  exact lowerCounitNotIso ((rariCounitIso_equivalentAdjunctions lowerAdj lowerAdj
    (Bicategory.Equivalence.id (Cat.of (Fin 1)))
    (Bicategory.Equivalence.id (Cat.of (Fin 2)))
    ((λ_ bottomChoice.toCatHom) ≪≫ (ρ_ bottomChoice.toCatHom).symm)).mp h)

end Moving

end
