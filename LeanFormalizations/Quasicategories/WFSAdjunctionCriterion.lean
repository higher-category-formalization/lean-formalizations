module

public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# The adjunction criterion for weak factorization systems

Cisinski, Proposition 2.1.12, 30 July 2026, printed pp. 32–33.
Riehl–Verity, Lemma C.2.6(ii) and Exercise C.2.iii (5 June 2025).
The actual mate-square and selected-lift statements C.2.6(i) are already provided
by `CategoryTheory.CommSq.right_adjoint` and `rightAdjointLiftStructEquiv`;
the ordinary-import tests exercise both parts of the same source item.
Here inverse image of a morphism property under a functor retains the
actual image of each map.
-/

public section

open CategoryTheory MorphismProperty

universe u v u' v'

namespace LeanFormalizations.Quasicategories

/-- An adjunction sends left maps of the first weak factorization system
to left maps of the second exactly when its right adjoint sends right
maps of the second to right maps of the first. -/
theorem weakFactorizationSystem_leftMap_iff_rightMap
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (A B : MorphismProperty C) (A' B' : MorphismProperty D)
    [IsWeakFactorizationSystem A B] [IsWeakFactorizationSystem A' B'] :
    A ≤ A'.inverseImage F ↔ B' ≤ B.inverseImage G := by
  constructor
  · intro h X Y p hp
    change B (G.map p)
    rw [← rlp_eq_of_wfs A B]
    intro K L i hi
    exact (adj.hasLiftingProperty_iff i p).1
      (hasLiftingProperty_of_wfs (F.map i) p (h i hi) hp)
  · intro h K L i hi
    change A' (F.map i)
    rw [← llp_eq_of_wfs A' B']
    intro X Y p hp
    exact (adj.hasLiftingProperty_iff i p).2
      (hasLiftingProperty_of_wfs i (G.map p) hi (h p hp))

end LeanFormalizations.Quasicategories
