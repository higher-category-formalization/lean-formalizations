module

import RiehlVerity.InfinityCosmos.RepresentableAdjunction

/-!
# Test both maps on the actual functor quasicategories
-/

open CategoryTheory Enriched SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.RepresentableAdjunctionTests

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (X : C)
  {A B : C} {f : A ⟶ B} {g : B ⟶ A}

example : ((underlyingFunctor (enrichedRepresentable K X)).map f).hom =
    (eCoyoneda SSet.{v} X).map f := by
  rw [enrichedRepresentable_map]
  rfl

example (L : Bicategory.Adjunction (ofHom f) (ofHom g)) :
    let P : SSet.QCat.{v} := ⟨sHom X A, K.functorSpaceQuasicategory X A⟩
    let Q : SSet.QCat.{v} := ⟨sHom X B, K.functorSpaceQuasicategory X B⟩
    Bicategory.Adjunction
      (ofHom (ObjectProperty.homMk ((eCoyoneda SSet.{v} X).map f) : P ⟶ Q))
      (ofHom (ObjectProperty.homMk ((eCoyoneda SSet.{v} X).map g) : Q ⟶ P)) :=
  representableAdjunction K X L

end LeanFormalizations.InfinityCosmos.RepresentableAdjunctionTests
