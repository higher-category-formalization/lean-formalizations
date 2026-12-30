module

public import LeanFormalizations.CategoryTheory.EilenbergZilberCostructuredArrow
public import LeanFormalizations.CategoryTheory.EilenbergZilberMinimalityCriteria
public import LeanFormalizations.CategoryTheory.PresheafSliceCylinder
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Transport

/-!
# Minimal fibrations

Cisinski, *Higher Categories and Homotopical Algebra*, Definition 5.1.14.
A fibration is minimal when its presheaf on the category of elements of
the base is a minimal complex for the induced model and exact cylinder.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite
open LeanFormalizations.PresheafCylinder

universe u v w w'

namespace LeanFormalizations.EilenbergZilber

noncomputable section

variable {A : Type u} [Category.{v} A] [ModelCategory (Aᵒᵖ ⥤ Type v)]

/-- Presheaves on the category of elements of the base presheaf. -/
public abbrev ElementPresheaves (Y : Aᵒᵖ ⥤ Type v) :=
  (CostructuredArrow yoneda Y)ᵒᵖ ⥤ Type v

/-- The induced model on presheaves on the category of elements, transported
from the slice whose three morphism classes are detected by forgetting the base. -/
@[instance_reducible] public def slicePresheafModel (Y : Aᵒᵖ ⥤ Type v) : ModelCategory (ElementPresheaves Y) := by
  let e := (overEquivPresheafCostructuredArrow Y).symm
  let : CategoryWithCofibrations (ElementPresheaves Y) :=
    ⟨(cofibrations (Over Y)).inverseImage e.functor⟩
  let : CategoryWithFibrations (ElementPresheaves Y) :=
    ⟨(fibrations (Over Y)).inverseImage e.functor⟩
  let : CategoryWithWeakEquivalences (ElementPresheaves Y) :=
    ⟨(weakEquivalences (Over Y)).inverseImage e.functor⟩
  exact ModelCategory.transport e rfl rfl rfl

omit [ModelCategory (Aᵒᵖ ⥤ Type v)] in
private theorem map_roundtrip_iff {Y : Aᵒᵖ ⥤ Type v}
    (P : MorphismProperty (Over Y)) [P.RespectsIso] {U V : Over Y} (f : U ⟶ V) :
    let e := overEquivPresheafCostructuredArrow Y
    P f ↔ P (e.inverse.map (e.functor.map f)) := by
  dsimp only
  let e := overEquivPresheafCostructuredArrow Y
  apply P.arrow_mk_iso_iff
  exact Arrow.isoMk (e.unitIso.app U) (e.unitIso.app V) (e.unitIso.hom.naturality f).symm

/-- Cofibrations of the induced model are the original cofibrations. -/
public theorem slicePresheaf_cofibration_iff {Y : Aᵒᵖ ⥤ Type v} {U V : Over Y}
    (f : U ⟶ V) :
    let := slicePresheafModel Y
    Cofibration ((overEquivPresheafCostructuredArrow Y).functor.map f) ↔ Cofibration f.left := by
  dsimp only
  let := slicePresheafModel Y
  exact (cofibration_iff _).trans <|
    (map_roundtrip_iff (cofibrations (Over Y)) f).symm.trans <|
      (cofibration_iff f).symm.trans (cofibrations_over_iff Y f)

/-- Fibrations of the induced model are the original fibrations. -/
public theorem slicePresheaf_fibration_iff {Y : Aᵒᵖ ⥤ Type v} {U V : Over Y}
    (f : U ⟶ V) :
    let := slicePresheafModel Y
    Fibration ((overEquivPresheafCostructuredArrow Y).functor.map f) ↔ Fibration f.left := by
  dsimp only
  let := slicePresheafModel Y
  exact (fibration_iff _).trans <|
    (map_roundtrip_iff (fibrations (Over Y)) f).symm.trans <|
      (fibration_iff f).symm.trans (fibrations_over_iff Y f)

/-- Weak equivalences of the induced model are the original weak equivalences. -/
public theorem slicePresheaf_weakEquivalence_iff {Y : Aᵒᵖ ⥤ Type v} {U V : Over Y}
    (f : U ⟶ V) :
    let := slicePresheafModel Y
    WeakEquivalence ((overEquivPresheafCostructuredArrow Y).functor.map f) ↔ WeakEquivalence f.left := by
  dsimp only
  let := slicePresheafModel Y
  exact (weakEquivalence_iff _).trans <|
    (map_roundtrip_iff (weakEquivalences (Over Y)) f).symm.trans <|
      (weakEquivalence_iff f).symm.trans (weakEquivalences_over_iff Y f)

private theorem slicePresheaf_preserves_weakEquivalences {Y : Aᵒᵖ ⥤ Type v}
    {U V : Over Y} (f : U ⟶ V) (hf : WeakEquivalence f) :
    let := slicePresheafModel Y
    WeakEquivalence ((overEquivPresheafCostructuredArrow Y).functor.map f) :=
  (slicePresheaf_weakEquivalence_iff f).mpr ((weakEquivalences_over_iff _ _).mp hf)

/-- The cylinder prescribed by §2.5.1, transported across the canonical
equivalence from the actual slice. -/
public def slicePresheafCylinder (I : RelativeCylinderData (Aᵒᵖ ⥤ Type v)) (Y : Aᵒᵖ ⥤ Type v) :
    let := slicePresheafModel Y
    RelativeCylinderData (ElementPresheaves Y) := by
  let := slicePresheafModel Y
  exact (I.slice Y).transport (overEquivPresheafCostructuredArrow Y)
    slicePresheaf_preserves_weakEquivalences

/-- The exactness clause for colimits is retained in the slice presheaf model. -/
public theorem preservesColimitsOfSize_slicePresheafCylinder
    (I : RelativeCylinderData (Aᵒᵖ ⥤ Type v))
    [PreservesColimitsOfSize.{w, w'} I.cylinder] (Y : Aᵒᵖ ⥤ Type v) :
    let := slicePresheafModel Y
    PreservesColimitsOfSize.{w, w'} (slicePresheafCylinder I Y).cylinder := by
  dsimp only
  let := slicePresheafModel Y
  let : PreservesColimitsOfSize.{w, w'} (I.slice Y).cylinder := I.preservesColimitsOfSize_slice Y
  unfold slicePresheafCylinder
  exact (I.slice Y).preservesColimitsOfSize_transport _ slicePresheaf_preserves_weakEquivalences

/-- Fibrancy in the slice presheaf model is precisely fibrancy of the actual
map to the base. -/
public theorem isFibrant_slicePresheaf_iff {X Y : Aᵒᵖ ⥤ Type v} (p : X ⟶ Y) :
    let := slicePresheafModel Y
    IsFibrant ((overEquivPresheafCostructuredArrow Y).functor.obj (Over.mk p)) ↔ Fibration p := by
  dsimp only
  let := slicePresheafModel Y
  let e := overEquivPresheafCostructuredArrow Y
  let f : Over.mk p ⟶ Over.mk (𝟙 Y) := Over.homMk p (Category.comp_id _)
  rw [isFibrant_iff_of_isTerminal (e.functor.map f) (Over.mkIdTerminal.isTerminalObj e.functor)]
  exact slicePresheaf_fibration_iff f

/-- Cisinski 5.1.14. In the induced slice model, the actual presheaf of a
minimal fibration is a minimal complex for the exact slice cylinder. -/
@[expose] public def IsMinimalFibration (E : EilenbergZilber A)
    (I : RelativeCylinderData (Aᵒᵖ ⥤ Type v)) {X Y : Aᵒᵖ ⥤ Type v} (p : X ⟶ Y) : Prop :=
  let := slicePresheafModel Y
  (E.costructuredArrow yoneda Y).IsMinimalComplex (slicePresheafCylinder I Y)
    ((overEquivPresheafCostructuredArrow Y).functor.obj (Over.mk p))

/-- A minimal fibration is a fibration in the original model. -/
public theorem IsMinimalFibration.fibration {E : EilenbergZilber A}
    {I : RelativeCylinderData (Aᵒᵖ ⥤ Type v)} {X Y : Aᵒᵖ ⥤ Type v} {p : X ⟶ Y}
    (h : E.IsMinimalFibration I p) : Fibration p := by
  unfold IsMinimalFibration at h
  exact (isFibrant_slicePresheaf_iff p).mp h.1

end

end LeanFormalizations.EilenbergZilber
