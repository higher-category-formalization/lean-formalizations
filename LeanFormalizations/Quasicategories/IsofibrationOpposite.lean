module

public import LeanFormalizations.Quasicategories.FibrationDuality
public import LeanFormalizations.Quasicategories.Isofibrations

/-!
# Opposites of isofibrations

Cisinski, *Higher Categories and Homotopical Algebra*, Corollary 3.3.19.
The opposite of the coherent interval has the same vertex labels, which
identifies the actual source inclusion after taking the opposite.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private def coherentIsoFromOp : coherentIso.{u}.op ⟶ coherentIso.{u} :=
  (coherentIso.homEquivVertices _).symm (fun x => nerveEquiv (opObjEquiv x))

private theorem coherentIsoFromOp_app_zero (x : coherentIso.{u}.op _⦋0⦌) :
    coherentIsoFromOp.app (op ⦋0⦌) x = opObjEquiv x := by
  apply nerveEquiv.injective
  change coherentIso.homEquivVertices _ coherentIsoFromOp x = nerveEquiv (opObjEquiv x)
  exact congrFun ((coherentIso.homEquivVertices _).apply_symm_apply _) x

private def coherentIsoToOp : coherentIso.{u} ⟶ coherentIso.{u}.op :=
  (opFunctorCompOpFunctorIso.app coherentIso).inv ≫ opFunctor.map coherentIsoFromOp

private theorem coherentIsoToOp_app_zero (x : coherentIso.{u} _⦋0⦌) :
    coherentIsoToOp.app (op ⦋0⦌) x = opObjEquiv.symm x := by
  change (opFunctor.map coherentIsoFromOp).app (op ⦋0⦌)
    ((opFunctorCompOpFunctorIso.app coherentIso).inv.app (op ⦋0⦌) x) = opObjEquiv.symm x
  rw [opFunctor_map, coherentIsoFromOp_app_zero]
  rfl

/-- The opposite of the walking coherent isomorphism is identified with the
walking coherent isomorphism with its original vertex labels. -/
def coherentIsoOpIso : coherentIso.{u}.op ≅ coherentIso.{u} where
  hom := coherentIsoFromOp
  inv := coherentIsoToOp
  hom_inv_id := by
    apply opEquivalence.fullyFaithfulFunctor.map_injective
    change opFunctor.map (coherentIsoFromOp ≫ coherentIsoToOp) = opFunctor.map (𝟙 _)
    apply (cancel_mono (opFunctorCompOpFunctorIso.app coherentIso).hom).mp
    apply (coherentIso.homEquivVertices _).injective
    funext x
    have hVertex (y : coherentIso.{u}.op _⦋0⦌) :
        (coherentIsoFromOp ≫ coherentIsoToOp).app (op ⦋0⦌) y = (𝟙 coherentIso.{u}.op : coherentIso.{u}.op ⟶ coherentIso.{u}.op).app (op ⦋0⦌) y := by
      change coherentIsoToOp.app (op ⦋0⦌) (coherentIsoFromOp.app (op ⦋0⦌) y) = y
      rw [coherentIsoFromOp_app_zero, coherentIsoToOp_app_zero, Equiv.symm_apply_apply]
    have hOpVertex :
        (opFunctor.map (coherentIsoFromOp ≫ coherentIsoToOp)).app (op ⦋0⦌) x =
          (opFunctor.map (𝟙 coherentIso.{u}.op)).app (op ⦋0⦌) x := by
      rw [opFunctor_map, opFunctor_map, hVertex]
    rw [coherentIso.homEquivVertices_comp_apply, coherentIso.homEquivVertices_comp_apply]
    rw [hOpVertex]
  inv_hom_id := by
    apply (coherentIso.homEquivVertices _).injective
    funext x
    rw [coherentIso.homEquivVertices_comp_apply]
    change nerveEquiv (coherentIsoFromOp.app (op ⦋0⦌) (coherentIsoToOp.app (op ⦋0⦌) x)) =
      nerveEquiv x
    rw [coherentIsoFromOp_app_zero, coherentIsoToOp_app_zero, Equiv.apply_symm_apply]

/-- The coherent interval comparison identifies the opposite of its marked
source inclusion with the original source inclusion. -/
def coherentIsoOpSourceIso : Arrow.mk (opFunctor.map coherentIso.sourceInclusion.{u}) ≅
    Arrow.mk coherentIso.sourceInclusion.{u} :=
  Arrow.isoMk (stdSimplex.opIso ⦋0⦌) coherentIsoOpIso (by
    change (stdSimplex.opIso ⦋0⦌).hom ≫ coherentIso.sourceInclusion =
      opFunctor.map coherentIso.sourceInclusion ≫ coherentIsoOpIso.hom
    rw [coherentIso.sourceInclusion_eq_const, comp_const]
    apply (coherentIso.homEquivVertices _).injective
    funext x
    rw [coherentIso.homEquivVertices_comp_apply]
    change nerveEquiv ((SSet.const coherentIso.x₀).app (op ⦋0⦌) x) =
      nerveEquiv (coherentIsoFromOp.app (op ⦋0⦌) ((opFunctor.map
        (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso)).app (op ⦋0⦌) x))
    rw [coherentIsoFromOp_app_zero, opFunctor_map, Equiv.apply_symm_apply]
    rfl)

/-- A simplicial map passes the isofibration lifting tests exactly when
its simplicial opposite does. -/
theorem quasicategoryIsofibrations_iff_op {X Y : SSet.{u}} (p : X ⟶ Y) :
    quasicategoryIsofibrations p ↔ quasicategoryIsofibrations (opFunctor.map p) := by
  rw [quasicategoryIsofibrations_iff, quasicategoryIsofibrations_iff,
    innerFibration_iff, innerFibration_iff]
  exact and_congr (innerFibrations_iff_op_innerFibrations p)
    ((opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence
      coherentIso.sourceInclusion p).symm.trans
        (HasLiftingProperty.iff_of_arrow_iso_left coherentIsoOpSourceIso _))

end LeanFormalizations.Quasicategories
