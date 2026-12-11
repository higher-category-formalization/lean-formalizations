module

public import LeanFormalizations.Quasicategories.MappingSpaceDuality
public import LeanFormalizations.Quasicategories.PointOvercategoryFinal
public import LeanFormalizations.Quasicategories.ConeFibersPushouts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# The initial identity in a point undercategory

The actual opposite point-slice isomorphism carries the constant joined
map at the source to the constant joined map at the opposite target.
Finality of the latter makes the identity in the undercategory initial.

See [HTT §1.2.12](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap1sec2-language.tex#L1153-L1175).
-/

public section

open CategoryTheory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The identity of a point in its actual point undercategory. -/
noncomputable def pointUndercategoryIdentity {X : SSet.{u}} (x : X _⦋0⦌) :
    (joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  (joinExtensionsSimplexEquiv _ ⦋0⦌).symm ⟨SSet.const x, SSet.comp_const _ _⟩

/-- The identity under a point projects to that point. -/
@[simp]
theorem joinExtensionsProjection_app_identity {X : SSet.{u}} (x : X _⦋0⦌) :
    (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app
        (op ⦋0⦌) (pointUndercategoryIdentity x) = x := by
  change SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫ SSet.const x) = x
  rw [SSet.comp_const, SSet.yonedaEquiv_const]

/-- The point slice comparison carries the actual undercategory identity to
the overcategory identity of the opposite vertex. -/
theorem oppositePointUndercategoryIso_app_identity {X : SSet.{u}} (x : X _⦋0⦌) :
    (oppositePointUndercategoryIso x).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (pointUndercategoryIdentity x)) =
      pointOvercategoryIdentity (SSet.opObjEquiv.symm x) := by
  apply Under.UnderMorphism.ext
  rw [oppositePointUndercategoryIso_app_right, Equiv.apply_symm_apply, pointOvercategoryIdentity_right]
  let T := simplicialJoin (Δ[0] : SSet.{u}) Δ[0]
  let t : T ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from T
  change _ ≫ (oppositeUnderJoinSimplexIso Δ[0] ⦋0⦌).inv ≫
    SSet.opFunctor.map (SSet.const (X := T) x) = SSet.const (SSet.opObjEquiv.symm x)
  rw [← SSet.comp_const t x, Functor.map_comp, opFunctor_map_const_vertex]
  simp only [SSet.comp_const]

/-- The identity is an initial vertex of the actual undercategory of a point. -/
theorem isInitial_pointUndercategoryIdentity {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) : IsInitial _ (pointUndercategoryIdentity x) := by
  let : X.op.Quasicategory := quasicategory_op
  change IsFinal _ (SSet.opObjEquiv.symm (pointUndercategoryIdentity x))
  let i := oppositePointUndercategoryIso x
  have hv := (isFinal_pointOvercategoryIdentity (SSet.opObjEquiv.symm x)).map_iso i.symm
  change IsFinal _ (i.inv.app (op ⦋0⦌) (pointOvercategoryIdentity (SSet.opObjEquiv.symm x))) at hv
  rw [← oppositePointUndercategoryIso_app_identity x] at hv
  have he := ConcreteCategory.congr_hom (congr_app i.hom_inv_id (op ⦋0⦌))
    (SSet.opObjEquiv.symm (pointUndercategoryIdentity x))
  exact he ▸ hv

end LeanFormalizations.Quasicategories
