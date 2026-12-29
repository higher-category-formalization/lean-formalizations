module

import RiehlVerity.InfinityCosmos.RepresentableAdjointCriterion
import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryRepresentables

/-! Recover both cells in the homotopy 2-category, testing the inverse mate
in the counit formula and the literal identity square in B.6.2. -/

open CategoryTheory Bicategory

universe u v

namespace LeanFormalizations.RepresentableAdjointCriterionTests

open InfinityCosmos HomotopyTwoCategory RepresentableAdjointCriterion

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B : C} (g : A ⟶ B)

theorem changes {f : B ⟶ A} (d : Bicategory.Adjunction (ofHom f) (ofHom g)) :
    ∃ (F : ∀ X : HomotopyTwoCategory C, (X ⟶ of B) ⥤ (X ⟶ of A))
      (b : ∀ X, CategoryTheory.Adjunction (F X) (postcomp X (ofHom g))),
      ∀ ⦃X Y : HomotopyTwoCategory C⦄ (k : Y ⟶ X),
        ∃ e : postcomp X (ofHom g) ⋙ precomp (of B) k =
            precomp (of A) k ⋙ postcomp Y (ofHom g),
          IsIso ((CategoryTheory.mateEquiv (G := precomp (of B) k) (H := precomp (of A) k)
            (b X) (b Y)).symm (eqToHom e)) :=
  (strict_iff (ofHom g)).mp ⟨_, ⟨d⟩⟩

variable (L : ∀ X : HomotopyTwoCategory C, (X ⟶ of B) ⥤ (X ⟶ of A))
  (a : ∀ X, CategoryTheory.Adjunction (L X) (postcomp X (ofHom g)))

private noncomputable abbrev component {X : HomotopyTwoCategory C} (k : X ⟶ of B) :
    (L X).obj (k ≫ 𝟙 (of B)) ⟶ k ≫ (L (of B)).obj (𝟙 (of B)) :=
  ((CategoryTheory.mateEquiv (G := precomp (of B) k) (H := precomp (of A) k)
    (a (of B)) (a X)).symm (associatorNatIsoMiddle k (ofHom g)).inv).app (𝟙 (of B))

theorem bothCells [∀ {X : HomotopyTwoCategory C} (k : X ⟶ of B), IsIso (component g L a k)] :
    ∃ d : Bicategory.Adjunction ((L (of B)).obj (𝟙 (of B))) (ofHom g),
      d.unit = (a (of B)).unit.app (𝟙 (of B)) ∧
        d.counit = inv (component g L a (ofHom g)) ≫
          (L (of A)).map ((ρ_ (ofHom g)).hom ≫ (λ_ (ofHom g)).inv) ≫
          (a (of A)).counit.app (𝟙 (of A)) := by
  obtain ⟨d, hd⟩ := recover (ofHom g) L a (fun k ↦ inferInstanceAs (IsIso (component g L a k)))
  refine ⟨d, hd, ?_⟩
  apply (cancel_epi (component g L a (ofHom g))).mp
  rw [IsIso.hom_inv_id_assoc]
  exact (counit_formula (ofHom g) L a d hd)

end LeanFormalizations.RepresentableAdjointCriterionTests
