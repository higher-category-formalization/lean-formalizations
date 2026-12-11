module

public import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
public import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# Ambient transport for cartesian fibrations

A commuting square of ambient isomorphisms transports prescribed-target
lifts and their cartesian marks. Applying this to the double-opposite
comparison gives cocartesianness of the actual opposite of a cartesian
fibration.

[HTT Definition 2.4.2.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L301-L310)
-/

public section

open CategoryTheory MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem cartesianFibrations_of_ambient_iso
    {X X' Y Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (e : X ≅ X') (f : Y ≅ Y') (h : p ≫ f.hom = e.hom ≫ p')
    (hp : cartesianFibrations p) : cartesianFibrations p' := by
  let arrow : Arrow.mk p ≅ Arrow.mk p' := Arrow.isoMk e f h.symm
  have hInv : p' ≫ f.inv = e.inv ≫ p := (Arrow.w arrow.inv).symm
  refine ⟨(innerFibrations.arrow_mk_iso_iff arrow).1 hp.1, ?_⟩
  intro x g hx
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  have hBase : (x ≫ e.inv) ≫ p = k ≫ (g ≫ f.inv) := by
    rw [Category.assoc, ← hInv, ← Category.assoc, hx, Category.assoc]
  obtain ⟨a, ha, hb, hCart⟩ := hp.2 (x ≫ e.inv) (g ≫ f.inv) hBase
  let i := leftJoinExtensionsRelativeComparisonIsoOfAmbient k e f
    a (a ≫ e.hom) p p' rfl h
  refine ⟨a ≫ e.hom, ?_, ?_, ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff i).1 hCart⟩
  · change k ≫ a ≫ e.hom = x
    rw [← Category.assoc, ha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [Category.assoc, ← h, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A commuting square with isomorphisms on both ambient simplicial sets
preserves and reflects cartesian fibrations. -/
theorem cartesianFibrations_iff_ambient_iso
    {X X' Y Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (e : X ≅ X') (f : Y ≅ Y') (h : p ≫ f.hom = e.hom ≫ p') :
    cartesianFibrations p ↔ cartesianFibrations p' := by
  let arrow : Arrow.mk p ≅ Arrow.mk p' := Arrow.isoMk e f h.symm
  have hInv : p' ≫ f.inv = e.inv ≫ p := (Arrow.w arrow.inv).symm
  exact ⟨cartesianFibrations_of_ambient_iso e f h,
    cartesianFibrations_of_ambient_iso e.symm f.symm hInv⟩

/-- A simplicial map is cartesian exactly when its opposite is cocartesian. -/
theorem cartesianFibrations_iff_op_cocartesianFibrations {X Y : SSet.{u}} (p : X ⟶ Y) :
    cartesianFibrations p ↔ cocartesianFibrations (SSet.opFunctor.map p) :=
  (cartesianFibrations_iff_ambient_iso (SSet.opFunctorCompOpFunctorIso.app X)
    (SSet.opFunctorCompOpFunctorIso.app Y) (SSet.opFunctorCompOpFunctorIso.hom.naturality p)).symm.trans
    (cocartesianFibrations_iff_op_cartesianFibrations (SSet.opFunctor.map p)).symm

end LeanFormalizations.Quasicategories
