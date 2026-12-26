module

import LeanFormalizations.CategoryTheory.TwoFunctorAdjunctionPreservation
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-! Ordinary-import controls for the actual specified equivalence and
adjunction images, and for the actual mates of moving square cells. -/

open CategoryTheory CategoryTheory.Bicategory LeanFormalizations.CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

section Generic

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
  {l₂ : c ⟶ d} {r₂ : d ⟶ c}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

-- Independent inverse-equivalence witnesses need not obey any triangles.
example (F : StrictPseudofunctor B C) {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (mapRawInverseEquivalenceData F.toPseudofunctor η ε).1 =
      (F.mapId a).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp f g ∧
    (mapRawInverseEquivalenceData F.toPseudofunctor η ε).2 =
      (F.mapComp g f).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId b :=
  ⟨rfl, rfl⟩

-- The actual given inverse data remain the image of those exact choices.
example (F : Pseudofunctor B C) (e : Bicategory.Equivalence a b) :
    (mapSpecifiedEquivalence F e).hom = F.map e.hom ∧
    (mapSpecifiedEquivalence F e).inv = F.map e.inv ∧
    (mapSpecifiedEquivalence F e).unit =
      (F.mapId a).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv ∧
    (mapSpecifiedEquivalence F e).counit =
      (F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId b :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Strict adjunctions retain the chosen unit and counit, not merely existence.
example (F : StrictPseudofunctor B C) :
    (F.mapAdjunction adj₁).unit =
      eqToHom (F.map_id a).symm ≫ F.map₂ adj₁.unit ≫ eqToHom (F.map_comp l₁ r₁) ∧
    (F.mapAdjunction adj₁).counit =
      eqToHom (F.map_comp r₁ l₁).symm ≫ F.map₂ adj₁.counit ≫ eqToHom (F.map_id b) :=
  strictMapAdjunctionCells F adj₁

example (F : StrictPseudofunctor B C) (e : Bicategory.Equivalence a b) :
    (mapSpecifiedEquivalence F.toPseudofunctor e).hom = F.map e.hom ∧
    (mapSpecifiedEquivalence F.toPseudofunctor e).inv = F.map e.inv :=
  ⟨rfl, rfl⟩

-- The square can move; equality of the two actual mate images would
-- force equality of the images of the original cells.
example (F : Pseudofunctor B C) {g : a ⟶ c} {h : b ⟶ d}
    (σ τ : g ≫ l₂ ⟶ l₁ ≫ h) (hn : F.map₂ σ ≠ F.map₂ τ) :
    F.map₂ (mateEquiv adj₁ adj₂ σ) ≠ F.map₂ (mateEquiv adj₁ adj₂ τ) := by
  intro hm
  have hc :
      mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)
        ((F.mapComp g l₂).inv ≫ F.map₂ σ ≫ (F.mapComp l₁ h).hom) =
      mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)
        ((F.mapComp g l₂).inv ≫ F.map₂ τ ≫ (F.mapComp l₁ h).hom) := by
    rw [mapSpecifiedMate, mapSpecifiedMate, hm]
  have hs := (mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)).injective hc
  exact hn ((cancel_mono (F.mapComp l₁ h).hom).mp
    ((cancel_epi (F.mapComp g l₂).inv).mp hs))

example (F : StrictPseudofunctor B C) {g : a ⟶ c} {h : b ⟶ d}
    (σ : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv (F.mapAdjunction adj₁) (F.mapAdjunction adj₂)
        (eqToHom (F.map_comp g l₂).symm ≫ F.map₂ σ ≫ eqToHom (F.map_comp l₁ h)) =
      eqToHom (F.map_comp r₁ g).symm ≫ F.map₂ (mateEquiv adj₁ adj₂ σ) ≫
        eqToHom (F.map_comp h r₂) :=
  strictMapSpecifiedMate F adj₁ adj₂ σ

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

-- The actual counit yields an explicitly supplied noninvertible square
-- with the identity adjunction on Fin 2 and lowerAdj on its other edge.
private def lowerSquare :
    collapse.toCatHom ≫ bottomChoice.toCatHom ⟶
      (𝟙 (Cat.of (Fin 2))) ≫ (𝟙 (Cat.of (Fin 2))) :=
  lowerAdj.counit ≫ (λ_ (𝟙 (Cat.of (Fin 2)))).inv

example : ¬ IsIso lowerSquare := by
  intro h
  change IsIso (lowerAdj.counit ≫ (λ_ (𝟙 (Cat.of (Fin 2)))).inv) at h
  exact lowerCounitNotIso ((isIso_comp_right_iff _ _).mp h)

-- For any moving target pseudofunctor the mate of that exact supplied
-- square is preserved; no assumption that the square or its mate is iso.
example {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : Pseudofunctor Cat.{0, 0} D) :
    mateEquiv (F.mapAdjunction (Bicategory.Adjunction.id (Cat.of (Fin 2))))
      (F.mapAdjunction lowerAdj)
      ((F.mapComp collapse.toCatHom bottomChoice.toCatHom).inv ≫
        F.map₂ lowerSquare ≫ (F.mapComp (𝟙 (Cat.of (Fin 2))) (𝟙 _)).hom) =
      (F.mapComp (𝟙 (Cat.of (Fin 2))) collapse.toCatHom).inv ≫
        F.map₂ (mateEquiv (Bicategory.Adjunction.id (Cat.of (Fin 2))) lowerAdj lowerSquare) ≫
        (F.mapComp (𝟙 (Cat.of (Fin 2))) collapse.toCatHom).hom :=
  mapSpecifiedMate F (Bicategory.Adjunction.id (Cat.of (Fin 2))) lowerAdj lowerSquare

end Moving

end
