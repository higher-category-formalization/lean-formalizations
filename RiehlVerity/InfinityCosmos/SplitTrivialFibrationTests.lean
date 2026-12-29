module

import RiehlVerity.InfinityCosmos.SplitTrivialFibration

/-!
# The chosen section and all three equations of the relative homotopy
-/

open CategoryTheory SimplicialCategory SSet

universe v u

namespace LeanFormalizations.InfinityCosmos.SplitTrivialFibrationTests

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {E B : C} (p : E ⟶ B)

example (hp : K.isofibrations p) (he : IsRepresentableEquivalence p) :
    ∃ (s : B ⟶ E) (α : E ⟶ (K.cotensor coherentIso E).obj),
      s ≫ p = 𝟙 B ∧ α ≫ K.coherentSourceEvaluation E = 𝟙 E ∧
      α ≫ K.coherentTargetEvaluation E = p ≫ s ∧
      α ≫ (K.cotensor coherentIso E).postcompose (K.cotensor coherentIso B) p =
        p ≫ (K.cotensor coherentIso B).diagonal ∧
      Nonempty (𝟙 (of E) ≅ ofHom p ≫ ofHom s) := by
  obtain ⟨d⟩ := (K.trivialFibration_iff_splitFiberHomotopy hp).mp he
  exact ⟨d.sectionMap, d.homotopy, d.section_eq, d.source, d.target, d.over, ⟨d.inverseIso K⟩⟩

example (hp : K.isofibrations p) (d : K.SplitFiberHomotopy p) :
    K.isofibrations p ∧ IsRepresentableEquivalence p :=
  ⟨hp, (K.trivialFibration_iff_splitFiberHomotopy hp).mpr ⟨d⟩⟩

example (A : C) : ∃ d : K.SplitFiberHomotopy (K.coherentSourceEvaluation A),
    d.sectionMap = (K.cotensor coherentIso A).diagonal :=
  K.splitFiberHomotopy_of_section (K.isofibration_coherentSourceEvaluation A)
    (K.representableEquivalence_coherentSourceEvaluation A) _
    (K.diagonal_coherentSourceEvaluation A)

end LeanFormalizations.InfinityCosmos.SplitTrivialFibrationTests
