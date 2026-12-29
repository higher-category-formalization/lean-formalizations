module

import RiehlVerity.InfinityCosmos.TransposeMateSquare
import RiehlVerity.InfinityCosmos.NerveRestriction
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import all RiehlVerity.InfinityCosmos.TwoMatesTests

open CategoryTheory Bicategory SimplicialCategory

namespace LeanFormalizations.InfinityCosmos.TransposeMateSquareTests

open HomotopyTwoCategory TwoMatesTests NerveRestriction

noncomputable section

/-- The counit const(0) → id in the walking arrow fails at 1. -/
theorem noninvertible : ¬ IsIso initial.counit := by
  intro h
  have back : (1 : Fin 2) ⟶ (0 : Fin 2) :=
    (inv initial.counit).toNatTrans.app (1 : Fin 2)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom back)

/-- The mate is id → const(1) and fails at 0. -/
theorem noninvertible_mate :
    ¬ IsIso (Bicategory.conjugateEquiv (Bicategory.Adjunction.id I)
      (TwoMatesTests.terminal.comp initial) initial.counit) := by
  intro h
  have back : (1 : Fin 2) ⟶ (0 : Fin 2) :=
    (inv (Bicategory.conjugateEquiv (Bicategory.Adjunction.id I)
      (TwoMatesTests.terminal.comp initial) initial.counit)).toNatTrans.app (0 : Fin 2)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom back)

private abbrev K := quasicategoryInfinityCosmos.{0}
private abbrev J := nerveQCat (Fin 2)
private abbrev F : J ⟶ J := nerveMapQCat (p ≫ e 0).toFunctor
private abbrev R : J ⟶ J := nerveMapQCat (p ≫ e 1).toFunctor

/-- Map the same adjunctions and transformation through the ordinary
nerve. Obtain an isomorphism in the enriched slice. -/
theorem walking :
    ∃ (l : leftRepresentation K (𝟙 J) ⟶ leftRepresentation K F)
      (m : rightRepresentation K (𝟙 J) ⟶ rightRepresentation K R)
      (s : Bicategory.Equivalence (of (leftRepresentation K (𝟙 J)))
        (of (rightRepresentation K (𝟙 J))))
      (t : Bicategory.Equivalence (of (leftRepresentation K F)) (of (rightRepresentation K R))),
      Nonempty (ofHom l ≫ t.hom ≅ s.hom ≫ ofHom m) := by
  obtain ⟨l, m, s, t, _, _, _, _, h⟩ := TransposeMateSquare.exists_square K (𝟙 J) F (𝟙 J) R
    (ordinaryNerve.mapAdjunction (Bicategory.Adjunction.id I))
    (ordinaryNerve.mapAdjunction (TwoMatesTests.terminal.comp initial)) (ordinaryNerve.map₂ initial.counit)
  exact ⟨_, _, s, t, h⟩

end

end LeanFormalizations.InfinityCosmos.TransposeMateSquareTests
