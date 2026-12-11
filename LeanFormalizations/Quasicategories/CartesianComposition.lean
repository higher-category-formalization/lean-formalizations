module

public import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
public import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# Composition of cartesian edges and fibrations

Opposite preserves composition of simplicial maps and represented
edges. The cocartesian composition laws then give the cartesian
edge and fibration composition laws.

[HTT Proposition 2.4.1.3 (3)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L37-L50)
[HTT Proposition 2.4.2.3](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L322-L330)
-/

open CategoryTheory MorphismProperty
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Cartesian edges for successive simplicial maps are cartesian for the composite. -/
theorem isCartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (hp : IsCartesianEdge p e)
    (hq : IsCartesianEdge q (e ≫ p)) : IsCartesianEdge (p ≫ q) e := by
  apply (isCartesianEdge_iff_isCocartesianEdge_op (p ≫ q) e).2
  rw [Functor.map_comp]
  apply isCocartesianEdge_comp (SSet.opFunctor.map p) (SSet.opFunctor.map q) (opEdgeMap e)
  · exact (isCartesianEdge_iff_isCocartesianEdge_op p e).1 hp
  · rw [← opEdgeMap_comp]
    exact (isCartesianEdge_iff_isCocartesianEdge_op q (e ≫ p)).1 hq

/-- Cartesian fibrations compose. -/
theorem cartesianFibrations_comp {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (hp : cartesianFibrations p) (hq : cartesianFibrations q) : cartesianFibrations (p ≫ q) := by
  apply (cartesianFibrations_iff_op_cocartesianFibrations (p ≫ q)).2
  rw [Functor.map_comp]
  exact cocartesianFibrations_comp (SSet.opFunctor.map p) (SSet.opFunctor.map q)
    ((cartesianFibrations_iff_op_cocartesianFibrations p).1 hp)
    ((cartesianFibrations_iff_op_cocartesianFibrations q).1 hq)

/-- Every simplicial isomorphism is a cartesian fibration. -/
theorem cartesianFibrations_of_isIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p] : cartesianFibrations p :=
  (cartesianFibrations_iff_op_cocartesianFibrations p).2
    (cocartesianFibrations_of_isIso (SSet.opFunctor.map p))

instance : cartesianFibrations.{u}.IsMultiplicative where
  id_mem X := cartesianFibrations_of_isIso (𝟙 X)
  comp_mem p q hp hq := cartesianFibrations_comp p q hp hq

end LeanFormalizations.Quasicategories
