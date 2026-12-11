module

public import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
public import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Base change of cartesian fibrations

Simplicial opposition preserves pullbacks. Applying the cartesian-to-
cocartesian correspondence transfers both base-change laws to cartesian
edges and fibrations.

[HTT Proposition 2.4.1.3 (2)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L37-L50)
[HTT Proposition 2.4.2.3 (2)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L322-L330)
-/

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Pulling back a simplicial map preserves cartesian edges. -/
theorem isCartesianEdge_of_isPullback {X X' Y Y' : SSet.{u}}
    {a : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {b : Y' ⟶ Y}
    (pb : IsPullback a p' p b) (e : (Δ[1] : SSet.{u}) ⟶ X')
    (he : IsCartesianEdge p (e ≫ a)) : IsCartesianEdge p' e := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  apply (isCartesianEdge_iff_isCocartesianEdge_op p' e).2
  apply isCocartesianEdge_of_isPullback (pb.map SSet.opFunctor) (opEdgeMap e)
  rw [← opEdgeMap_comp]
  exact (isCartesianEdge_iff_isCocartesianEdge_op p (e ≫ a)).1 he

/-- Cartesian fibrations are stable under actual simplicial base change. -/
theorem cartesianFibrations_of_isPullback {X X' Y Y' : SSet.{u}}
    {a : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {b : Y' ⟶ Y}
    (pb : IsPullback a p' p b) (hp : cartesianFibrations p) : cartesianFibrations p' := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact (cartesianFibrations_iff_op_cocartesianFibrations p').2
    (cocartesianFibrations_of_isPullback (pb.map SSet.opFunctor)
      ((cartesianFibrations_iff_op_cocartesianFibrations p).1 hp))

instance : cartesianFibrations.{u}.IsStableUnderBaseChange where
  of_isPullback := cartesianFibrations_of_isPullback

end LeanFormalizations.Quasicategories
