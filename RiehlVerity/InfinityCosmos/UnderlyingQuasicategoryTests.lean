module

import all RiehlVerity.InfinityCosmos.UnderlyingQuasicategory
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences

/-! Applying Definition 1.3.10 in qCat. Compare the evaluation argument in
[PointedEvaluationTriangles](https://github.com/higher-category-formalization/higher-topos-theory/blob/eeaa357c8275d90eaea4c638c414d7d46e9d4ec3/HigherToposTheory/Chapter4/PointedEvaluationTriangles.lean#L62-L83).
-/
open CategoryTheory Enriched MonoidalCategory MonoidalClosed SimplicialCategory Limits SSet
universe u

namespace LeanFormalizations.InfinityCosmos.UnderlyingQuasicategoryTests
open HomotopyTwoCategory

noncomputable section

private def pt : QCat.{u} := ⟨𝟙_ SSet.{u},
  (quasicategory_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2
    ⟨innerFibrations.of_isIso _⟩⟩

private def ht : IsTerminal pt := IsTerminal.ofUniqueHom
  (fun Q ↦ ObjectProperty.homMk (CartesianMonoidalCategory.isTerminalTensorUnit.from Q.obj))
  (fun _ _ ↦ ObjectProperty.hom_ext _ (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _))

private theorem localEq (A B : SSet.{u}) :
    curry (sHomComp (𝟙_ SSet.{u}) A B) ≫ (pre (unitNatIso.app A).hom).app
      (sHom (𝟙_ SSet.{u}) B) = (ihom A).map (unitNatIso.app B).hom := by
  apply uncurry_injective (A := A)
  erw [uncurry_pre_app, uncurry_curry, uncurry_ihom_map]
  have h (X : SSet.{u}) : curry (λ_ X).hom = (unitNatIso.app X).hom := by
    simp [unitNatIso, curry_eq, Adjunction.id]
  rw [← h A, ← h B]
  apply uncurry_injective
  change uncurry (_ ≫ eComp SSet (𝟙_ SSet.{u}) A B) = _
  erw [SSet.eComp_eq_monoidalClosed_comp, comp_eq, uncurry_natural_left, uncurry_curry,
    uncurry_natural_left, uncurry_curry, compTranspose_eq,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
    uncurry_curry, ← leftUnitor_tensor_hom_assoc]

theorem qcat : IsCosmosOfInfinityOneCategories quasicategoryInfinityCosmos.{u} := by
  apply (isCosmosOfInfinityOneCategories_iff _ ht).mpr
  constructor
  · intro A
    let i : functorQCat quasicategoryInfinityCosmos pt A ≅ A :=
      ObjectProperty.isoMk Quasicategory (unitNatIso.app A.obj).symm
    exact ⟨A, i.hom, IsRepresentableEquivalence.of_isIso i.hom⟩
  · intro A B
    let : IsIso ((pre (unitNatIso.app A.obj).hom).app (sHom (𝟙_ SSet.{u}) B.obj)) := pre_iso _ _
    have h := SSet.categoricalEquivalences.of_isIso ((ihom A.obj).map (unitNatIso.app B.obj).hom)
    rw [← localEq] at h
    exact SSet.categoricalEquivalences.of_postcomp _ _ (SSet.categoricalEquivalences.of_isIso
      ((pre (unitNatIso.app A.obj).hom).app (sHom (𝟙_ SSet.{u}) B.obj))) h

end
end LeanFormalizations.InfinityCosmos.UnderlyingQuasicategoryTests
