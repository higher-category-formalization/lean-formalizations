module

public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Ken Brown's preservation lemma

Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.2.7.
The target carries a class of morphisms satisfying two-out-of-three and
containing the isomorphisms.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty

namespace LeanFormalizations.KenBrown

variable {C D : Type*} [Category* C] [Category* D] [ModelCategory C]

/-- A functor that sends trivial cofibrations between cofibrant objects into
`W` also sends weak equivalences between cofibrant objects into `W`. -/
theorem map_weakEquivalence_of_cofibrant (F : C ⥤ D) (W : MorphismProperty D)
    [W.HasTwoOutOfThreeProperty] (hW : isomorphisms D ≤ W)
    (hF : ∀ ⦃X Y : C⦄ (i : X ⟶ Y)
      [IsCofibrant X] [IsCofibrant Y] [Cofibration i] [WeakEquivalence i], W (F.map i))
    {X Y : C} (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] :
    W (F.map f) := by
  obtain ⟨h⟩ : Nonempty (CofibrantBrownFactorization f) := inferInstance
  let : IsCofibrant h.Z := isCofibrant_of_cofibration h.s
  let : Cofibration h.i := (cofibration_iff h.i).2 h.hi
  have hs : W (F.map h.s ≫ F.map h.p) := by
    rw [← F.map_comp, h.s_p]
    exact hW _ ((isomorphisms.iff _).2 inferInstance)
  have hp := W.of_precomp (F.map h.s) (F.map h.p) (hF h.s) hs
  rw [← h.fac, F.map_comp]
  exact W.comp_mem _ _ (hF h.i) hp

end LeanFormalizations.KenBrown
