module

import LeanFormalizations.Topology.SimplicialHomologyGluing
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Tests for simplicial homology pushout gluing

Narrow-import verification of `LeanFormalizations.Topology.SimplicialHomologyGluing`:
1. The crossed interval attachment `(∂Δ[1] ↪ Δ[1]) ⊗ Δ[1]` glued along `∂Δ[1] ⊗ Δ[1] ⟶ Δ[0] ⊗ Δ[1]`
   induces a quasi-isomorphism on `SSet.chainComplexMap` with arbitrary module coefficients and
   specifically with integral coefficients `ℤ`, agreeing with the chain-level pushout comparison.
2. The boundary inclusion `∂Δ[1] ↪ Δ[1]` is genuinely NOT a quasi-isomorphism with integral
   coefficients (it collapses the two connected components in `H₀`), showing that the crossed
   interval test goes beyond cobase change of a quasi-isomorphism.
-/

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Topology.SimplicialHomologyGluing

universe u

namespace LeanFormalizations.Topology.SimplicialHomologyGluingTests

/-- Contracting homotopy `fst X Δ[1] ≫ ι₀ ~ 𝟙 (X ⊗ Δ[1])` defined via pointwise `min` on `Δ[1]`. -/
private noncomputable def cylinderRetractHomotopy (X : SSet.{u}) :
    SSet.Homotopy (fst X (Δ[1] : SSet.{u}) ≫ SSet.ι₀) (𝟙 (X ⊗ (Δ[1] : SSet.{u}))) where
  h :=
    { app := fun m ↦ TypeCat.ofHom fun p : ((X ⊗ (Δ[1] : SSet.{u})) ⊗ (Δ[1] : SSet.{u})).obj m ↦
        (p.1.1,
          stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk
              { toFun := fun k ↦ min (stdSimplex.asOrderHom p.1.2 k) (stdSimplex.asOrderHom p.2 k)
                monotone' := fun _ _ h ↦
                  min_le_min ((stdSimplex.asOrderHom p.1.2).monotone h)
                    ((stdSimplex.asOrderHom p.2).monotone h) }))
      naturality := fun _ _ _ ↦ by
        ext p
        rfl }
  h₀ := by
    ext m p
    · rfl
    · apply stdSimplex.objEquiv.injective
      ext k
      exact congrArg Fin.val (min_eq_right (Fin.zero_le (stdSimplex.asOrderHom p.2 k)))
  h₁ := by
    ext m p
    · rfl
    · apply stdSimplex.objEquiv.injective
      ext k
      exact congrArg Fin.val (min_eq_left (Fin.le_last (stdSimplex.asOrderHom p.2 k)))
  rel := by
    apply CartesianMonoidalCategory.hom_ext
    · ext m ⟨⟨_, hx⟩, _⟩
      exact False.elim hx
    · ext m ⟨⟨_, hx⟩, _⟩
      exact False.elim hx

/-- For any simplicial set `X`, the projection `fst : X ⊗ Δ[1] ⟶ X` induces a quasi-isomorphism
on `SSet.chainComplexMap` with coefficients in any `R : C`. -/
private lemma quasiIso_chainComplexMap_fst_interval
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C) (X : SSet.{u}) :
    QuasiIso (SSet.chainComplexMap (fst X (Δ[1] : SSet.{u})) R) := by
  rw [quasiIso_iff]
  intro d
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨SSet.homologyMap (SSet.ι₀ (X := X)) R d, ?_, ?_⟩⟩
  · rw [← SSet.homologyMap_comp, (cylinderRetractHomotopy X).congr_homologyMap R d,
      SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, SSet.ι₀_fst, SSet.homologyMap_id]

/-- Boundary inclusion `∂Δ[1] ↪ Δ[1]`. -/
private abbrev intervalBoundaryInclusion : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι

/-- Attaching map `∂Δ[1] ⟶ Δ[0]` collapsing the two endpoints of `Δ[1]` to the single vertex,
so the pushout is the simplicial circle `S¹ = Δ[0] ⨿_{∂Δ[1]} Δ[1]`. -/
private noncomputable abbrev intervalCircleAttach : (∂Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  SSet.const (stdSimplex.obj₀Equiv.{0}.symm 0)

/-- The actual pushout comparison morphism from the interval attachment crossed throughout with
`Δ[1]` down to the original interval attachment `Δ[0] ⨿_{∂Δ[1]} Δ[1]`. -/
private noncomputable def intervalAttachmentCrossedPushoutMap :
    pushout (intervalCircleAttach ▷ (Δ[1] : SSet.{0}))
      (intervalBoundaryInclusion ▷ (Δ[1] : SSet.{0})) ⟶
    pushout intervalCircleAttach intervalBoundaryInclusion :=
  pushout.map
    (intervalCircleAttach ▷ (Δ[1] : SSet.{0}))
    (intervalBoundaryInclusion ▷ (Δ[1] : SSet.{0}))
    intervalCircleAttach
    intervalBoundaryInclusion
    (fst (Δ[0] : SSet.{0}) Δ[1])
    (fst (Δ[1] : SSet.{0}) Δ[1])
    (fst (∂Δ[1] : SSet.{0}) Δ[1])
    (by simp)
    (by simp)

/-- For any ring `R` and fixed `R`-module `M`, the actual pushout comparison map from the
`Δ[1]`-crossed interval attachment diagram down to the original interval attachment diagram
induces a quasi-isomorphism on `SSet.chainComplexMap`. -/
private theorem intervalAttachment_pushoutMap_quasiIso
    {R : Type} [Ring R] (M : ModuleCat.{0} R) :
    QuasiIso (SSet.chainComplexMap intervalAttachmentCrossedPushoutMap M) := by
  have : Mono (intervalBoundaryInclusion ▷ (Δ[1] : SSet.{0})) :=
    (MonoidalCategory.tensorRight (Δ[1] : SSet.{0})).map_mono intervalBoundaryInclusion
  have := quasiIso_chainComplexMap_fst_interval M (∂Δ[1] : SSet.{0})
  have := quasiIso_chainComplexMap_fst_interval M (Δ[1] : SSet.{0})
  have := quasiIso_chainComplexMap_fst_interval M (Δ[0] : SSet.{0})
  exact quasiIso_chainComplexMap_pushoutMap_module M
    (f₁ := intervalBoundaryInclusion ▷ (Δ[1] : SSet.{0}))
    (g₁ := intervalCircleAttach ▷ (Δ[1] : SSet.{0}))
    (f₂ := intervalBoundaryInclusion)
    (g₂ := intervalCircleAttach)
    (α := fst (∂Δ[1] : SSet.{0}) Δ[1])
    (α' := fst (Δ[1] : SSet.{0}) Δ[1])
    (β := fst (Δ[0] : SSet.{0}) Δ[1])
    (by simp) (by simp)

/-- Integral specialization of the crossed-interval pushout gluing test. -/
example :
    QuasiIso (SSet.chainComplexMap intervalAttachmentCrossedPushoutMap (ModuleCat.of ℤ ℤ)) :=
  intervalAttachment_pushoutMap_quasiIso (ModuleCat.of ℤ ℤ)

/-- Verify that `SSet.chainComplexMap intervalAttachmentCrossedPushoutMap (ModuleCat.of ℤ ℤ)`
is literally the pushout comparison map on the pushout squares of integral chain complexes. -/
example :
    SSet.chainComplexMap intervalAttachmentCrossedPushoutMap (ModuleCat.of ℤ ℤ) =
      (isPushout_chainComplexMap_of_isPushout (ModuleCat.of ℤ ℤ)
        (IsPushout.of_hasPushout (intervalCircleAttach ▷ (Δ[1] : SSet.{0}))
          (intervalBoundaryInclusion ▷ (Δ[1] : SSet.{0})))).desc
        (SSet.chainComplexMap (fst (Δ[0] : SSet.{0}) Δ[1]) (ModuleCat.of ℤ ℤ) ≫
          SSet.chainComplexMap (pushout.inl intervalCircleAttach intervalBoundaryInclusion)
            (ModuleCat.of ℤ ℤ))
        (SSet.chainComplexMap (fst (Δ[1] : SSet.{0}) Δ[1]) (ModuleCat.of ℤ ℤ) ≫
          SSet.chainComplexMap (pushout.inr intervalCircleAttach intervalBoundaryInclusion)
            (ModuleCat.of ℤ ℤ))
        (by
          simp only [← Functor.map_comp_assoc, whiskerRight_fst]
          rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
            pushout.condition]) :=
  chainComplexMap_pushoutMap_eq_desc (ModuleCat.of ℤ ℤ)
    (f₁ := intervalBoundaryInclusion ▷ (Δ[1] : SSet.{0}))
    (g₁ := intervalCircleAttach ▷ (Δ[1] : SSet.{0}))
    (f₂ := intervalBoundaryInclusion)
    (g₂ := intervalCircleAttach)
    (α := fst (∂Δ[1] : SSet.{0}) Δ[1])
    (α' := fst (Δ[1] : SSet.{0}) Δ[1])
    (β := fst (Δ[0] : SSet.{0}) Δ[1])
    (by simp) (by simp)

/-- Pushout-crossed-square reading: since `SSet` is monoidal closed, crossing the original
pushout square `sq₂` throughout with `Δ[1]` yields a pushout square `sq₂.map (tensorRight Δ[1])`,
and `quasiIso_chainComplexMap_of_isPushout_map_module` directly yields `QuasiIso` for
`fst (pushout g f) Δ[1]` with integral coefficients (without invoking homotopy invariance on
the pushout itself). -/
example :
    QuasiIso (SSet.chainComplexMap
      (fst (pushout intervalCircleAttach intervalBoundaryInclusion) (Δ[1] : SSet.{0}))
      (ModuleCat.of ℤ ℤ)) := by
  have : Mono (intervalBoundaryInclusion ▷ (Δ[1] : SSet.{0})) :=
    (MonoidalCategory.tensorRight (Δ[1] : SSet.{0})).map_mono intervalBoundaryInclusion
  have := quasiIso_chainComplexMap_fst_interval (ModuleCat.of ℤ ℤ) (∂Δ[1] : SSet.{0})
  have := quasiIso_chainComplexMap_fst_interval (ModuleCat.of ℤ ℤ) (Δ[1] : SSet.{0})
  have := quasiIso_chainComplexMap_fst_interval (ModuleCat.of ℤ ℤ) (Δ[0] : SSet.{0})
  have hsq₁ : IsPushout
      (intervalCircleAttach ▷ (Δ[1] : SSet.{0}))
      (intervalBoundaryInclusion ▷ (Δ[1] : SSet.{0}))
      ((pushout.inl intervalCircleAttach intervalBoundaryInclusion) ▷ (Δ[1] : SSet.{0}))
      ((pushout.inr intervalCircleAttach intervalBoundaryInclusion) ▷ (Δ[1] : SSet.{0})) :=
    (IsPushout.of_hasPushout intervalCircleAttach intervalBoundaryInclusion).map
      (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))
  exact quasiIso_chainComplexMap_of_isPushout_map_module (ModuleCat.of ℤ ℤ) hsq₁
    (IsPushout.of_hasPushout intervalCircleAttach intervalBoundaryInclusion)
    (α := fst (∂Δ[1] : SSet.{0}) Δ[1])
    (α' := fst (Δ[1] : SSet.{0}) Δ[1])
    (β := fst (Δ[0] : SSet.{0}) Δ[1])
    (β' := fst (pushout intervalCircleAttach intervalBoundaryInclusion) Δ[1])
    (by simp) (by simp) (by simp) (by simp)

/-- Nontriviality witness: the boundary inclusion `∂Δ[1] ↪ Δ[1]` changes `H₀(-; ℤ)`, hence is
NOT a quasi-isomorphism on `SSet.chainComplexMap` with coefficients in `ℤ`. This shows that
the crossed-interval pushout gluing test genuinely leaves the scope of cobase change of a
quasi-isomorphism. -/
example :
    ¬ QuasiIso (SSet.chainComplexMap intervalBoundaryInclusion (ModuleCat.of ℤ ℤ)) := by
  intro hq
  have : IsIso (SSet.homologyMap intervalBoundaryInclusion (ModuleCat.of ℤ ℤ) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 0).1 (hq.quasiIsoAt 0)
  have hmono : Mono (SSet.homologyMap intervalBoundaryInclusion (ModuleCat.of ℤ ℤ) 0) :=
    inferInstance
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let v₀ : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.{0}.symm 0, by simp [SSet.boundary_obj_eq_univ]⟩
  let v₁ : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.{0}.symm 1, by simp [SSet.boundary_obj_eq_univ]⟩
  have hv_ne : v₀ ≠ v₁ := by
    intro h
    have h01 := congrArg (fun x : (∂Δ[1] : SSet.{0}) _⦋0⦌ ↦ stdSimplex.obj₀Equiv x.1) h
    have h01' : (0 : Fin 2) = 1 := h01
    exact Fin.zero_ne_one h01'
  have hd_zero : ((∂Δ[1] : SSet.{0}).chainComplex M).d 1 0 = 0 := by
    apply SSet.chainComplex_hom_ext
    intro x
    have hconst : (∂Δ[1] : SSet.{0}).δ (0 : Fin 2) x = (∂Δ[1] : SSet.{0}).δ (1 : Fin 2) x := by
      have hx := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
      obtain ⟨j, hj⟩ := hx
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k
      have hk0 : stdSimplex.asOrderHom x.1 0 ≠ j := fun h ↦ hj ⟨0, h⟩
      have hk1 : stdSimplex.asOrderHom x.1 1 ≠ j := fun h ↦ hj ⟨1, h⟩
      have heq : stdSimplex.asOrderHom x.1 1 = stdSimplex.asOrderHom x.1 0 := by
        generalize ha : stdSimplex.asOrderHom x.1 0 = a at hk0 ⊢
        generalize hb : stdSimplex.asOrderHom x.1 1 = b at hk1 ⊢
        fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all
      exact congrArg Fin.val heq
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
    simp [hconst]
  let ι₀_pt : M ⟶ ((∂Δ[1] : SSet.{0}).chainComplex M).X 0 :=
    (∂Δ[1] : SSet.{0}).ιChainComplex v₀
  let ι₁_pt : M ⟶ ((∂Δ[1] : SSet.{0}).chainComplex M).X 0 :=
    (∂Δ[1] : SSet.{0}).ιChainComplex v₁
  let z₀ : M ⟶ ((∂Δ[1] : SSet.{0}).chainComplex M).cycles 0 :=
    ((∂Δ[1] : SSet.{0}).chainComplex M).liftCycles ι₀_pt 0 (by simp) (by simp)
  let z₁ : M ⟶ ((∂Δ[1] : SSet.{0}).chainComplex M).cycles 0 :=
    ((∂Δ[1] : SSet.{0}).chainComplex M).liftCycles ι₁_pt 0 (by simp) (by simp)
  let h₀_pt : M ⟶ (∂Δ[1] : SSet.{0}).homology M 0 :=
    z₀ ≫ ((∂Δ[1] : SSet.{0}).chainComplex M).homologyπ 0
  let h₁_pt : M ⟶ (∂Δ[1] : SSet.{0}).homology M 0 :=
    z₁ ≫ ((∂Δ[1] : SSet.{0}).chainComplex M).homologyπ 0
  have h_eq_in_Δ1 :
      h₀_pt ≫ SSet.homologyMap intervalBoundaryInclusion M 0 =
        h₁_pt ≫ SSet.homologyMap intervalBoundaryInclusion M 0 := by
    let e : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objMk .id
    let ce : M ⟶ ((Δ[1] : SSet.{0}).chainComplex M).X 1 :=
      (Δ[1] : SSet.{0}).ιChainComplex e
    have hbdry : ce ≫ ((Δ[1] : SSet.{0}).chainComplex M).d 1 0 =
        ι₁_pt ≫ (SSet.chainComplexMap intervalBoundaryInclusion M).f 0 -
        ι₀_pt ≫ (SSet.chainComplexMap intervalBoundaryInclusion M).f 0 := by
      have hδ0 : (Δ[1] : SSet.{0}).δ (0 : Fin 2) e = v₁.1 := by
        apply stdSimplex.objEquiv.injective
        ext k
        fin_cases k
        rfl
      have hδ1 : (Δ[1] : SSet.{0}).δ (1 : Fin 2) e = v₀.1 := by
        apply stdSimplex.objEquiv.injective
        ext k
        fin_cases k
        rfl
      dsimp [ce, ι₀_pt, ι₁_pt]
      rw [SSet.ιChainComplex_d, Fin.sum_univ_two, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
      simp [hδ0, hδ1, sub_eq_add_neg]
    have hdiff :
        (z₁ ≫ HomologicalComplex.cyclesMap (SSet.chainComplexMap intervalBoundaryInclusion M) 0 -
         z₀ ≫ HomologicalComplex.cyclesMap (SSet.chainComplexMap intervalBoundaryInclusion M) 0) =
        ce ≫ ((Δ[1] : SSet.{0}).chainComplex M).toCycles 1 0 := by
      rw [← cancel_mono (((Δ[1] : SSet.{0}).chainComplex M).iCycles 0)]
      simp only [Preadditive.sub_comp, Category.assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.toCycles_i, z₁, z₀, hbdry]
    have hcomp :
        (h₁_pt - h₀_pt) ≫ SSet.homologyMap intervalBoundaryInclusion M 0 = 0 := by
      dsimp [h₁_pt, h₀_pt, SSet.homologyMap]
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc,
        HomologicalComplex.homologyπ_naturality,
        ← Category.assoc, ← Category.assoc, ← Preadditive.sub_comp, hdiff,
        Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
    exact (sub_eq_zero.1 (by simpa [Preadditive.sub_comp] using hcomp)).symm
  have h_eq : h₀_pt = h₁_pt := (cancel_mono _).1 h_eq_in_Δ1
  have htoCycles : ((∂Δ[1] : SSet.{0}).chainComplex M).toCycles 1 0 = 0 := by
    rw [← cancel_mono (((∂Δ[1] : SSet.{0}).chainComplex M).iCycles 0), zero_comp,
      HomologicalComplex.toCycles_i, hd_zero]
  have : IsIso (((∂Δ[1] : SSet.{0}).chainComplex M).homologyπ 0) :=
    CokernelCofork.IsColimit.isIso_π _
      (((∂Δ[1] : SSet.{0}).chainComplex M).homologyIsCokernel 1 0 (by simp)) htoCycles
  have hz_eq : z₀ = z₁ := (cancel_mono _).1 h_eq
  have hι_eq : ι₀_pt = ι₁_pt := by
    have := congrArg (· ≫ ((∂Δ[1] : SSet.{0}).chainComplex M).iCycles 0) hz_eq
    simpa [z₀, z₁] using this
  let proj : ((∂Δ[1] : SSet.{0}).chainComplex M).X 0 ⟶ M :=
    Sigma.desc fun x ↦ if x = v₀ then 𝟙 M else 0
  have h01 : (𝟙 M : M ⟶ M) = 0 := by
    have h1 : ι₀_pt ≫ proj = 𝟙 M := by simp [ι₀_pt, SSet.ιChainComplex, proj]
    have h2 : ι₁_pt ≫ proj = 0 := by simp [ι₁_pt, SSet.ιChainComplex, proj, hv_ne.symm]
    rw [← h1, hι_eq, h2]
  have h10 : (1 : ℤ) = 0 := by
    have := congrArg (fun f : M ⟶ M ↦ f.hom (1 : ℤ)) h01
    simp [M] at this
  exact one_ne_zero h10

end LeanFormalizations.Topology.SimplicialHomologyGluingTests
