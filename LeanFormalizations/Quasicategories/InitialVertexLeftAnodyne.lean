module

public import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.OvercategoryOpposite
public import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Left anodyneness of an initial vertex inclusion

Simplicial opposition turns the actual inclusion of an initial vertex into
the inclusion of a final vertex, up to the standard point isomorphism.
The right-anodyne final-vertex theorem transfers to left anodyneness.

See [HTT §1.2.12](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap1sec2-language.tex#L1153-L1175)
and the dual of the identity inclusion in
[HTT §4.1.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L526-L544).
-/

public section

open CategoryTheory MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The inclusion of an initial vertex in a simplicial set is left anodyne. -/
theorem IsInitial.leftAnodyneExtensions_point {W : SSet.{u}} {v : W _⦋0⦌}
    (hv : IsInitial W v) :
    leftAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ W) := by
  let f : (Δ[0] : SSet.{u}) ⟶ W := SSet.const v
  let e := SSet.stdSimplex.opIso.{u} ⦋0⦌
  have hc : e.inv ≫ SSet.opFunctor.map f = SSet.const (SSet.opObjEquiv.symm v) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have hp : rightAnodyneExtensions (e.inv ≫ SSet.opFunctor.map f) := by
    rw [hc]
    exact IsFinal.rightAnodyneExtensions_point hv
  let a : Arrow.mk (e.inv ≫ SSet.opFunctor.map f) ≅ Arrow.mk (SSet.opFunctor.map f) :=
    Arrow.isoMk e.symm (Iso.refl _) (by
      change e.inv ≫ SSet.opFunctor.map f = (e.inv ≫ SSet.opFunctor.map f) ≫ 𝟙 _
      rw [Category.comp_id])
  exact (leftAnodyneExtensions_iff_op_rightAnodyneExtensions f).2
    ((rightFibrations.{u}.llp.arrow_mk_iso_iff a).1 hp)

end LeanFormalizations.Quasicategories
