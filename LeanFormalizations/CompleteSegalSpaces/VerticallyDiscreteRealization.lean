module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveRowZero

import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Realization of vertically discrete simplicial spaces

The composite of the coherent nerve and zero-row functors is naturally
isomorphic to the identity. Its left adjoint is the composite of vertical
discreteness and coherent realization, so this composite also recovers the
input. This is the vertical-degree-zero case of the external-product formula
used in the proof of Riehl–Verity, *Elements of ∞-Category Theory*,
Proposition E.2.2(ii), citing Joyal–Tierney §2.11.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The composite of the two ambient adjunctions in the model comparison. -/
noncomputable def verticallyDiscreteRealizationAdjunction :
    verticallyDiscrete.{u} ⋙ coherentNerveRealization.{u} ⊣ coherentNerve.{u} ⋙ rowZero.{u} :=
  verticallyDiscreteAdjRowZero.comp coherentNerveAdjunction

/-- Coherent realization of the vertically discrete simplicial space recovers
the input simplicial set naturally. -/
noncomputable def verticallyDiscreteRealizationIso :
    verticallyDiscrete.{u} ⋙ coherentNerveRealization.{u} ≅ 𝟭 SSet.{u} :=
  (verticallyDiscreteRealizationAdjunction.ofNatIsoRight
    coherentNerveCompRowZeroIso).leftAdjointUniq Adjunction.id

/-- Under the composite adjunction, the realization comparison corresponds
to the inverse of the zero-row comparison. -/
theorem verticallyDiscreteRealizationIso_hom_mate (A : SSet.{u}) :
    verticallyDiscreteRealizationAdjunction.homEquiv A A
        (verticallyDiscreteRealizationIso.hom.app A) =
      coherentNerveCompRowZeroIso.inv.app A := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (verticallyDiscreteRealizationAdjunction.ofNatIsoRight coherentNerveCompRowZeroIso)
    Adjunction.id A
  change (verticallyDiscreteRealizationAdjunction.ofNatIsoRight
    coherentNerveCompRowZeroIso).homEquiv A A (verticallyDiscreteRealizationIso.hom.app A) = 𝟙 A at h
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
  simpa only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Category.id_comp] using
    congrArg (fun f ↦ f ≫ coherentNerveCompRowZeroIso.inv.app A) h

/-- The mate of the recovery map under the two successive ambient adjunctions. -/
theorem verticallyDiscreteRealizationIso_hom_mate_comp (A : SSet.{u}) :
    verticallyDiscreteAdjRowZero.homEquiv A (coherentNerve.obj A)
        (coherentNerveAdjunction.homEquiv (verticallyDiscrete.obj A) A
          (verticallyDiscreteRealizationIso.hom.app A)) =
      coherentNerveCompRowZeroIso.inv.app A := by
  have h := verticallyDiscreteRealizationIso_hom_mate A
  change (verticallyDiscreteAdjRowZero.comp coherentNerveAdjunction).homEquiv A A
    (verticallyDiscreteRealizationIso.hom.app A) = _ at h
  rw [Adjunction.comp_homEquiv] at h
  exact h

-- Realization recovers the inclusions of both vertices in the walking arrow.
example (v : Fin 2) :
    let i : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.const _ _ v)
    (verticallyDiscrete ⋙ coherentNerveRealization).map i ≫
        verticallyDiscreteRealizationIso.hom.app Δ[1] =
      verticallyDiscreteRealizationIso.hom.app Δ[0] ≫ i := by
  intro i
  exact verticallyDiscreteRealizationIso.hom.naturality i

end LeanFormalizations.CompleteSegalSpaces
