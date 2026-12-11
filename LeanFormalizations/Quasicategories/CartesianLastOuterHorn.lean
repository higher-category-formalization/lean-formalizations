module

public import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
public import LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# The last outer horn criterion for cartesian edges

Reversal carries actual last outer horns with their final edge and exact
base simplex to first outer horns. Applying the cocartesian criterion
gives the terminal horn lifting condition for cartesian edges.

[HTT §2.4.1 terminal horn criterion](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L69-L75)
-/

open CategoryTheory
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- An edge is cartesian exactly when every last outer horn with that final
edge lifts over its prescribed base simplex. -/
theorem isCartesianEdge_iff_hasLift_lastOuterHorn {X Y : SSet.{u}} (p : X ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ X) : IsCartesianEdge p e ↔
      ∀ (n : ℕ) {d : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X}
        {c : Δ[0 + n + 2] ⟶ Y} (sq : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p c),
        lastOuterHornFinalEdge n ≫ d = e → sq.HasLift :=
  (isCartesianEdge_iff_isCocartesianEdge_op p e).trans
    ((isCocartesianEdge_iff_hasLift_firstOuterHorn (SSet.opFunctor.map p) (opEdgeMap e)).trans
      (op_firstOuterHorn_iff_hasLift_lastOuterHorn p e))

end LeanFormalizations.Quasicategories
