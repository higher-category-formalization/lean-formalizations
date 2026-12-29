module

import RiehlVerity.Quasicategories.JoinDependentProduct

open CategoryTheory Limits SSet
open scoped Simplicial CategoryTheory.Prod

namespace LeanFormalizations.JoinDependentProductTests

open Quasicategories Quasicategories.JoinEndpoint

noncomputable section

private abbrev pt := (Δ[0] : SSet.{0})
private abbrev source := (stdSimplex.δ (1 : Fin 2) : pt ⟶ Δ[1])
private abbrev target := (stdSimplex.δ (0 : Fin 2) : pt ⟶ Δ[1])
private abbrev labels : SSet.{0} × SSet.{0} := (⊥_ _, pt)

local instance : (Over.pullback endpoints.{0}).IsLeftAdjoint :=
  simplicialSlicePullback_isLeftAdjoint _

private abbrev piLabels :=
  (Over.pullback endpoints.{0}).rightAdjoint.obj (endpointSum.obj labels)

private theorem no_source : IsEmpty (Over.mk source ⟶ piLabels) := by
  refine ⟨fun f ↦ ?_⟩
  let k := f ≫ joinChosenDependentProductIso.{0}.inv.app labels
  have h : k.left ≫ simplicialJoinColor labels.1 labels.2 = source := k.w
  let a := (isPullback_simplicialJoinInl_color labels.1 labels.2).lift k.left (𝟙 pt)
    (h.trans (Category.id_comp _).symm)
  have hi : IsInitial ((⊥_ SSet.{0}).obj (Opposite.op ⦋0⦌)) :=
    IsInitial.isInitialObj ((evaluation _ (Type 0)).obj (Opposite.op ⦋0⦌)) _ initialIsInitial
  exact ((Types.initial_iff_empty _).mp ⟨hi⟩).false (a.app _ (stdSimplex.obj₀Equiv.symm 0))

private theorem has_target : Nonempty (Over.mk target ⟶ piLabels) := by
  have h : simplicialJoinInr labels.1 labels.2 ≫ simplicialJoinColor labels.1 labels.2 =
      target := by
    rw [(isPullback_simplicialJoinInr_color labels.1 labels.2).w]
    exact (congrArg (· ≫ target) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 pt))).trans
      (Category.id_comp target)
  let k : Over.mk target ⟶ joinOver.obj labels := Over.homMk (simplicialJoinInr _ _) h
  exact ⟨k ≫ joinChosenDependentProductIso.{0}.hom.app labels⟩

private theorem recover (A : Over (Δ[1] : SSet.{0})) (D : SSet.{0} × SSet.{0})
    (q : fibers.obj A ⟶ D) :
    let adj := Adjunction.ofIsLeftAdjoint (Over.pullback endpoints.{0})
    let h := (adj.homEquiv A (endpointSum.obj D))
      (fibersSumIso.inv.app A ≫ endpointSum.map q)
    h ≫ joinChosenDependentProductIso.inv.app D = adjunction.homEquiv A D q := by
  intro adj h
  apply (cancel_mono (joinChosenDependentProductIso.hom.app D)).mp
  erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  apply (adj.homEquiv A (endpointSum.obj D)).symm.injective
  apply (cancel_epi (fibersSumIso.hom.app A)).mp
  unfold h
  erw [Equiv.symm_apply_apply, Iso.hom_inv_id_app_assoc]
  exact (joinDependentProductIso_transpose adj A D q).symm

end
end LeanFormalizations.JoinDependentProductTests
