module

public import LeanFormalizations.CompleteSegalSpaces.Basic
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The coherent nerve and zero row on the fibrant models

The coherent nerve and zero-row functors restrict to the full subcategories
of quasicategories and complete Segal spaces. The natural recovery of each
simplicial set from the zero row of its coherent nerve lifts to these
categories. This gives a section of the zero-row comparison used in
Riehl–Verity, *Elements of ∞-Category Theory*, E.2.2.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The coherent nerve of a quasicategory is a complete Segal space. -/
noncomputable def coherentNerveOnQCat : SSet.QCat.{u} ⥤ CompleteSegalSpace.{u} :=
  ObjectProperty.lift IsCompleteSegalSpaceSpec
    (ObjectProperty.ι SSet.Quasicategory ⋙ coherentNerve) fun A => by
      let : SSet.Quasicategory A.obj := A.property
      exact coherentNerve_completeSegal_conditions_of_quasicategory A.obj

/-- The zero row of a complete Segal space is a quasicategory. -/
def rowZeroOnCompleteSegalSpaces : CompleteSegalSpace.{u} ⥤ SSet.QCat.{u} :=
  ObjectProperty.lift SSet.Quasicategory
    (ObjectProperty.ι IsCompleteSegalSpaceSpec ⋙ rowZero) fun X =>
      X.property.1.quasicategory_rowZero

/-- The restricted nerve uses the underlying map of simplicial spaces. -/
theorem coherentNerveOnQCat_map_hom {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    (coherentNerveOnQCat.map f).hom = coherentNerve.map f.hom := rfl

/-- The restricted zero row uses the underlying map of simplicial sets. -/
theorem rowZeroOnCompleteSegalSpaces_map_hom {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y) :
    (rowZeroOnCompleteSegalSpaces.map f).hom = rowZero.map f.hom := rfl

/-- The zero row of the coherent nerve naturally recovers the original
quasicategory via the existing ambient isomorphism. -/
noncomputable def coherentNerveOnQCatCompRowZeroIso :
    coherentNerveOnQCat.{u} ⋙ rowZeroOnCompleteSegalSpaces.{u} ≅ 𝟭 SSet.QCat.{u} :=
  NatIso.ofComponents
    (fun A => ObjectProperty.isoMk SSet.Quasicategory (coherentNerveCompRowZeroIso.app A.obj))
    (fun {A B} f => by
      apply (ObjectProperty.ι SSet.Quasicategory).map_injective
      exact coherentNerveCompRowZeroIso.hom.naturality f.hom)

/-- The bundled recovery uses the canonical ambient comparison component. -/
theorem coherentNerveOnQCatCompRowZeroIso_hom_app_hom (A : SSet.QCat.{u}) :
    (coherentNerveOnQCatCompRowZeroIso.hom.app A).hom =
      coherentNerveCompRowZeroIso.hom.app A.obj := rfl

/-- Every quasicategory is recovered up to isomorphism from the zero row
of a complete Segal space. -/
theorem rowZeroOnCompleteSegalSpaces_essSurj : rowZeroOnCompleteSegalSpaces.{u}.EssSurj where
  mem_essImage A := ⟨coherentNerveOnQCat.obj A, ⟨coherentNerveOnQCatCompRowZeroIso.app A⟩⟩

-- Recovery is natural even at the walking-arrow map collapsing both vertices
-- to its target. Both vertices have distinct preimages in the recovered row.
set_option backward.isDefEq.respectTransparency false in
example :
    let A : SSet.QCat.{u} := ⟨Δ[1], by
      let e := SSet.stdSimplex.isoNerve.{u} 1
      constructor
      intro n j f h0 hn
      obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hn (f ≫ e.hom)
      exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩⟩
    let f : A ⟶ A := ObjectProperty.homMk
      (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (1 : Fin 2)))
    let e := coherentNerveOnQCatCompRowZeroIso.app A
    let v (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ A.obj :=
      SSet.stdSimplex.map (SimplexCategory.const _ _ i)
    f ≠ 𝟙 A ∧
      (coherentNerveOnQCat ⋙ rowZeroOnCompleteSegalSpaces).map f ≫ e.hom = e.hom ≫ f ∧
      v 0 ≫ e.inv.hom ≠ v 1 ≫ e.inv.hom := by
  intro A f e v
  refine ⟨?_, coherentNerveOnQCatCompRowZeroIso.hom.naturality f, ?_⟩
  · intro h
    have h' := congrArg (fun k : A ⟶ A => k.hom) h
    change SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ (1 : Fin 2)) =
      𝟙 (Δ[1] : SSet.{u}) at h'
    rw [← SSet.stdSimplex.map_id ⦋1⦌] at h'
    have hf := SSet.stdSimplex.map_injective h'
    have hVertex := congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => g.toOrderHom (0 : Fin 2)) hf
    exact (by decide : (1 : Fin 2) ≠ 0) hVertex
  · intro h
    have h' := (cancel_mono e.inv.hom).1 h
    have hv := SSet.stdSimplex.map_injective h'
    have hVertex := congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => g.toOrderHom (0 : Fin 1)) hv
    exact (by decide : (0 : Fin 2) ≠ 1) hVertex

end LeanFormalizations.CompleteSegalSpaces
