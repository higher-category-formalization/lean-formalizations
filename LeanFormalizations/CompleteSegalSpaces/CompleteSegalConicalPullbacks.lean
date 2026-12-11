module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
public import LeanFormalizations.CompleteSegalSpaces.ModelEnrichedComparison
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalPullbacks
public import Mathlib.CategoryTheory.Limits.FullSubcategory

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Conical pullbacks of complete Segal spaces

The full-subcategory inclusion creates the ambient pullback along a
Reedy fibration. The simplicial representable is the zero row of
the ambient internal-hom functor, so it preserves these limits. Thus the
created pullbacks are conical for the zero-row enrichment, as required
by Riehl–Verity, *Elements of ∞-Category Theory*, 1.2.1, A.5.3–A.5.4,
E.1.1 and E.2.2.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Enriched Limits MonoidalCategory MonoidalClosed
open scoped LeanFormalizations.CompleteSegalSpaces MonoidalClosed Simplicial

universe u v w

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition in the native enrichment is zero row of ambient postcomposition. -/
theorem eHomWhiskerLeft_eq_rowZero_map (A : CompleteSegalSpace.{u})
    {B C : CompleteSegalSpace.{u}} (f : B ⟶ C) :
    eHomWhiskerLeft SSet.{u} A f = rowZero.map ((ihom A.obj).map f.hom) := by
  let H := (ihom A.obj).obj B.obj
  let J := (ihom B.obj).obj C.obj
  change (ρ_ (rowZero.obj H)).inv ≫ rowZero.obj H ◁ rowZeroUnitHomEquiv J (curry' f.hom) ≫
    Functor.LaxMonoidal.μ rowZero H J ≫ rowZero.map (MonoidalClosed.comp A.obj B.obj C.obj) = _
  rw [rowZeroUnitHomEquiv_apply, whiskerLeft_comp_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.right_unitality_inv_assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The simplicial representable out of a complete Segal space is the
underlying zero row of its ambient internal hom. -/
@[no_expose]
noncomputable def completeSegalSpace_eCoyonedaIso (A : CompleteSegalSpace.{u}) :
    eCoyoneda SSet.{u} A ≅ ObjectProperty.ι IsCompleteSegalSpaceSpec ⋙ ihom A.obj ⋙ rowZero := by
  refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
  intro B C f
  simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact eHomWhiskerLeft_eq_rowZero_map A f

/-- The actual simplicial representables preserve every limit
preserved by the complete Segal space inclusion. -/
theorem completeSegalSpace_preservesLimit_eCoyoneda {D : Type v} [Category.{w} D]
    (F : D ⥤ CompleteSegalSpace.{u})
    [PreservesLimit F (ObjectProperty.ι IsCompleteSegalSpaceSpec)] (A : CompleteSegalSpace.{u}) :
    PreservesLimit F (eCoyoneda SSet.{u} A) := by
  let : PreservesLimitsOfShape D (ihom A.obj) :=
    (ihom.adjunction A.obj).rightAdjoint_preservesLimits.preservesLimitsOfShape
  let : PreservesLimitsOfShape D rowZero.{u} :=
    verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits.preservesLimitsOfShape
  exact preservesLimit_of_natIso F (completeSegalSpace_eCoyonedaIso A).symm

/-- The inclusion of complete Segal spaces creates pullbacks along
Reedy fibrations. -/
@[instance_reducible]
noncomputable def createsPullbackOfReedyFibration {X Y Z : CompleteSegalSpace.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hf : IsReedyFibration f.hom) :
    CreatesLimit (cospan f g) (ObjectProperty.ι IsCompleteSegalSpaceSpec) := by
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  refine createsLimitFullSubcategoryInclusion' (cospan f g)
    ((IsLimit.postcomposeInvEquiv (cospanCompIso I f g) (limit.cone _)).symm
      (limit.isLimit (cospan (I.map f) (I.map g)))) ?_
  exact isCompleteSegalSpaceSpec_of_isPullback (IsPullback.of_hasPullback (I.map f) (I.map g))
    hf X.property Z.property Y.property

/-- Pullbacks along Reedy fibrations are conical in the zero-row
simplicial enrichment of complete Segal spaces. -/
theorem hasConicalPullbackOfReedyFibration {X Y Z : CompleteSegalSpace.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hf : IsReedyFibration f.hom) :
    HasConicalPullback SSet.{u} f g := by
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  let : HasLimit (cospan f g ⋙ I) := hasLimit_of_iso (cospanCompIso I f g).symm
  let := createsPullbackOfReedyFibration f g hf
  exact
    { toHasLimit := hasLimit_of_created (cospan f g) I
      preservesLimit_eCoyoneda A := completeSegalSpace_preservesLimit_eCoyoneda _ A }

-- Pull the groupoid-factor projection back along the first edge of a
-- two-simplex. Test the actual enriched pullback square out of the walking
-- arrow, with both legs inherited from the conical pullback.
set_option backward.isDefEq.respectTransparency false in
example :
    let B := nerve (Fin 3)
    let C := nerve (Fin 2)
    let A := SSet.coherentIso.{0} ⨯ B
    let Z := coherentNerveOnQCat.obj (⟨B, inferInstance⟩ : SSet.QCat.{0})
    let Y := coherentNerveOnQCat.obj (⟨C, inferInstance⟩ : SSet.QCat.{0})
    let r : A ⟶ B := prod.snd
    let hr : SSet.quasicategoryIsofibrations r :=
      SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
        (SSet.quasicategoryIsofibrations_terminal_from SSet.coherentIso)
    letI : SSet.InnerFibration r := ((SSet.quasicategoryIsofibrations_iff r).1 hr).1
    let X := coherentNerveOnQCat.obj (⟨A, SSet.quasicategory_of_innerFibration r⟩ : SSet.QCat.{0})
    let f : X ⟶ Z := ObjectProperty.homMk (coherentNerve.map r)
    let g : Y ⟶ Z :=
      ObjectProperty.homMk (coherentNerve.map (nerveMap (Fin.castSuccOrderEmb (n := 2)).monotone.functor))
    Nonempty (CreatesLimit (cospan f g) (ObjectProperty.ι IsCompleteSegalSpaceSpec)) ∧
      ∃ h : HasConicalPullback SSet.{0} f g,
        letI : HasPullback f g := h.toHasLimit
        let H := eCoyoneda SSet.{0} Y
        IsPullback (H.map (pullback.fst f g)) (H.map (pullback.snd f g)) (H.map f) (H.map g) := by
  intro B C A Z Y r hr X f g
  have hf : IsReedyFibration f.hom := by
    change IsReedyFibration (coherentNerve.map r)
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hr
  let h := hasConicalPullbackOfReedyFibration f g hf
  refine ⟨⟨createsPullbackOfReedyFibration f g hf⟩, h, ?_⟩
  let : HasConicalPullback SSet.{0} f g := h
  exact (eCoyoneda SSet.{0} Y).map_isPullback (IsPullback.of_hasPullback f g)

end LeanFormalizations.CompleteSegalSpaces
