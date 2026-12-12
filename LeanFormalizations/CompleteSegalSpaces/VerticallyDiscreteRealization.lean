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

private noncomputable abbrev recoveryAdjunct (A : SSet.{u}) :
    verticallyDiscrete.obj A ⟶ coherentNerve.obj A :=
  coherentNerveAdjunction.homEquiv _ _ (verticallyDiscreteRealizationIso.hom.app A)

/-- Inverse vertically discrete recovery followed by realization of its
adjunct gives a natural map into the realization of the coherent nerve. -/
noncomputable def coherentNerveCounitSection :
    𝟭 SSet.{u} ⟶ coherentNerve.{u} ⋙ coherentNerveRealization.{u} where
  app A := verticallyDiscreteRealizationIso.inv.app A ≫
    coherentNerveRealization.map (recoveryAdjunct A)
  naturality {A B} f := by
    let R := coherentNerveRealization.{u}
    let a := coherentNerveAdjunction.{u}
    let e := verticallyDiscreteRealizationIso.{u}
    have hWeight : verticallyDiscrete.map f ≫ recoveryAdjunct B =
        recoveryAdjunct A ≫ coherentNerve.map f := by
      change verticallyDiscrete.map f ≫ a.homEquiv _ _ (e.hom.app B) =
        a.homEquiv _ _ (e.hom.app A) ≫ coherentNerve.map f
      rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_right]
      exact congrArg (a.homEquiv _ _) (e.hom.naturality f)
    have hRecovery : f ≫ e.inv.app B = e.inv.app A ≫ R.map (verticallyDiscrete.map f) :=
      e.inv.naturality f
    change f ≫ e.inv.app B ≫ R.map (recoveryAdjunct B) =
      (e.inv.app A ≫ R.map (recoveryAdjunct A)) ≫ R.map (coherentNerve.map f)
    calc
      _ = e.inv.app A ≫ R.map (verticallyDiscrete.map f ≫ recoveryAdjunct B) := by
        rw [← Category.assoc, hRecovery, Category.assoc, R.map_comp]
      _ = _ := by rw [hWeight, R.map_comp, Category.assoc]

/-- At each simplicial set the section realizes the adjunct of the
vertical-discrete comparison after applying its inverse. -/
theorem coherentNerveCounitSection_app (A : SSet.{u}) :
    coherentNerveCounitSection.app A = verticallyDiscreteRealizationIso.inv.app A ≫
      coherentNerveRealization.map (coherentNerveAdjunction.homEquiv _ _
        (verticallyDiscreteRealizationIso.hom.app A)) := by
  rfl

/-- The natural section splits the counit of the existing coherent
realization–nerve adjunction. -/
theorem coherentNerveCounitSection_comp_counit :
    coherentNerveCounitSection.{u} ≫ coherentNerveAdjunction.counit = 𝟙 (𝟭 SSet.{u}) := by
  apply NatTrans.ext
  funext A
  let a := coherentNerveAdjunction.{u}
  let e := verticallyDiscreteRealizationIso.{u}
  have h : coherentNerveRealization.map (recoveryAdjunct A) ≫ a.counit.app A =
      e.hom.app A := by
    change (a.homEquiv _ _).symm (a.homEquiv _ _ (e.hom.app A)) = e.hom.app A
    exact Equiv.symm_apply_apply _ _
  change (e.inv.app A ≫ coherentNerveRealization.map (recoveryAdjunct A)) ≫ a.counit.app A = 𝟙 A
  rw [Category.assoc, h, Iso.inv_hom_id_app]
  rfl

-- Realization recovers the inclusions of both vertices in the walking arrow.
example (v : Fin 2) :
    let i : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.const _ _ v)
    (verticallyDiscrete ⋙ coherentNerveRealization).map i ≫
        verticallyDiscreteRealizationIso.hom.app Δ[1] =
      verticallyDiscreteRealizationIso.hom.app Δ[0] ≫ i := by
  intro i
  exact verticallyDiscreteRealizationIso.hom.naturality i

-- The two actual endpoint maps survive in the realized coherent nerve and
-- the original counit returns each endpoint individually.
example :
    let v (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
      SSet.stdSimplex.map (SimplexCategory.const _ _ i)
    (∀ i, v i ≫ coherentNerveCounitSection.app Δ[1] ≫
      coherentNerveAdjunction.counit.app Δ[1] = v i) ∧
    v 0 ≫ coherentNerveCounitSection.app Δ[1] ≠ v 1 ≫ coherentNerveCounitSection.app Δ[1] := by
  intro v
  have hSection : coherentNerveCounitSection.app Δ[1] ≫
      coherentNerveAdjunction.counit.app Δ[1] = 𝟙 (Δ[1] : SSet.{u}) :=
    congrArg (fun t => t.app Δ[1]) coherentNerveCounitSection_comp_counit
  have hVertex (i : Fin 2) : v i ≫ coherentNerveCounitSection.app Δ[1] ≫
      coherentNerveAdjunction.counit.app Δ[1] = v i := by rw [hSection, Category.comp_id]
  refine ⟨hVertex, ?_⟩
  intro h
  have h' := congrArg (· ≫ coherentNerveAdjunction.counit.app Δ[1]) h
  simp only [Category.assoc, hVertex] at h'
  have hs := SSet.stdSimplex.map_injective h'
  have hCoordinate := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => f.toOrderHom (0 : Fin 1)) hs
  exact (by decide : (0 : Fin 2) ≠ 1) hCoordinate

end LeanFormalizations.CompleteSegalSpaces
