module

import RiehlVerity.InfinityCosmos.RepresentableInitial

open CategoryTheory Limits SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.RepresentableInitialTests

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {T A : C}
    (K : InfinityCosmos C) (hT : IsTerminal T) (i : T ⟶ A)

/-- Use the represented hypothesis at just one probe, with a prescribed
cell. Every competing cell must agree with it. -/
theorem compare (X : C) (t : IsTerminal (functorQCat K X T))
    (h : IsInitialElement t (ofHom (postcomposeQCat K X i)))
    (f : X ⟶ A) (a b : ofHom (hT.from X ≫ i) ⟶ ofHom f) : a = b := by
  obtain ⟨u⟩ := RepresentableInitial.unique K hT i X t h (ofHom f)
  exact (u.uniq a).trans (u.uniq b).symm

/-- Supply actual postcomposition adjunctions without presupposing
the universal property in the original cosmos. -/
theorem recover
    (h : ∀ X : C, Nonempty (Bicategory.Adjunction (ofHom (postcomposeQCat K X i))
      (ofHom (postcomposeQCat K X (hT.from A))))) :
    Nonempty (Bicategory.Adjunction (ofHom i) (ofHom (hT.from A))) := by
  apply (isInitialElement_iff K hT (ofHom i)).mpr
  intro X f
  obtain ⟨t⟩ := RepresentableInitial.terminal K hT X
  apply RepresentableInitial.unique K hT i X t _ f
  unfold IsInitialElement
  rw [t.hom_ext (t.from _) (postcomposeQCat K X (hT.from A))]
  exact h X

theorem terminal (Q : SSet.QCat.{v}) (t : IsTerminal Q) (X : SSet.QCat.{v}) :
    ∃ s : IsTerminal (functorQCat quasicategoryInfinityCosmos X Q),
      IsInitialElement s (ofHom (postcomposeQCat quasicategoryInfinityCosmos X (𝟙 Q))) := by
  apply (RepresentableInitial.iff_representably quasicategoryInfinityCosmos t (𝟙 Q)).mp _ X
  apply (isInitialElement_iff quasicategoryInfinityCosmos t _).mpr
  exact fun Y f ↦ ⟨terminalTwoCellUnique quasicategoryInfinityCosmos t Y _ f⟩

end LeanFormalizations.InfinityCosmos.RepresentableInitialTests
