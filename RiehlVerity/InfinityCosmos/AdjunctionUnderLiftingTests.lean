module

import RiehlVerity.InfinityCosmos.AdjunctionUnderLifting

open CategoryTheory Bicategory

universe u v w u' v' w'

namespace LeanFormalizations.AdjunctionUnderLiftingTests

open InfinityCosmos AbsoluteLifting AdjunctionUnderLifting

variable {M : Type u} [Bicategory.{w, v} M] [Strict M] {A B C : M}
  {k : B ⟶ A} {l : B ⟶ C} {r : C ⟶ B} {f : A ⟶ C} {u : C ⟶ A}
  {N : Type u'} [Bicategory.{w', v'} N] [Strict N] (F : StrictPseudofunctor M N)

theorem factor (a : f ⊣ u) (b : l ⊣ r) (p : k ≫ f = l) (q : l ≫ u = k)
    (_hu : k ◁ a.unit = eqToHom (by rw [← Strict.assoc, p, q, Strict.comp_id]))
    (hc : l ◁ a.counit = eqToHom (by rw [← Strict.assoc, q, p, Strict.comp_id]))
    {X : M} (y : X ⟶ C) (x : X ⟶ B) (χ : x ≫ k ⟶ y ≫ u) :
    ∃! ζ : x ⟶ y ≫ r, rightFactor (RightLift.mk r
      (eqToHom (show r ≫ k = (r ≫ l) ≫ u by rw [Strict.assoc, q]) ≫
        b.counit ▷ u ≫ (λ_ u).hom)) y x ζ = χ :=
  ((isAbsKan_iff_bijective_rightFactor _).mp (right a b p q hc) X y x).existsUnique χ

theorem imageFactor (a : f ⊣ u) (b : l ⊣ r) (p : k ≫ f = l) (q : l ≫ u = k)
    (hc : l ◁ a.counit = eqToHom (by rw [← Strict.assoc, q, p, Strict.comp_id]))
    {X : N} (y : X ⟶ F.obj C) (x : X ⟶ F.obj B) (χ : x ≫ F.map k ⟶ y ≫ F.map u) :
    ∃! ζ : x ⟶ y ≫ F.map r, rightFactor (RightLift.mk (F.map r)
      (eqToHom (F.map_comp r k).symm ≫ F.map₂
        (eqToHom (show r ≫ k = (r ≫ l) ≫ u by rw [Strict.assoc, q]) ≫
          b.counit ▷ u ≫ (λ_ u).hom))) y x ζ = χ :=
  ((isAbsKan_iff_bijective_rightFactor _).mp (map_right F a b p q hc) X y x).existsUnique χ

theorem imageFactorDual (a : u ⊣ f) (b : r ⊣ l) (p : k ≫ f = l) (q : l ≫ u = k)
    (hu : l ◁ a.unit = eqToHom (by rw [← Strict.assoc, q, p, Strict.comp_id]))
    {X : N} (y : X ⟶ F.obj C) (x : X ⟶ F.obj B) (χ : y ≫ F.map u ⟶ x ≫ F.map k) :
    ∃! ζ : y ≫ F.map r ⟶ x, leftFactor (LeftLift.mk (F.map r)
      (F.map₂ ((λ_ u).inv ≫ b.unit ▷ u ≫
        eqToHom (show (r ≫ l) ≫ u = r ≫ k by rw [Strict.assoc, q])) ≫
        eqToHom (F.map_comp r k))) y x ζ = χ :=
  ((isAbsKan_iff_bijective_leftFactor _).mp (map_left F a b p q hu) X y x).existsUnique χ

end LeanFormalizations.AdjunctionUnderLiftingTests
