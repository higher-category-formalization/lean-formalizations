module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Pushout gluing for simplicial homology

Given a morphism between two pushout squares of simplicial sets whose attaching maps are
monomorphisms, if the three comparison maps on the input spans induce quasi-isomorphisms on
`SSet.chainComplexMap` with coefficients in an object `R` of an abelian category `C` with
coproducts, then the induced comparison map on the pushouts also induces a quasi-isomorphism.

We also record the pushout-comparison specialization (`pushout.map`), the identification of its
chain map with the pushout comparison morphism on chain complexes, and the concrete specialization
to a fixed module `M : ModuleCat.{u} R` over a ring `R`.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Topology.SimplicialHomologyGluing

section HomologySequenceMiddle

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex C c)} (φ : S₁ ⟶ S₂)
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)

open HomologicalComplex HomologySequence ComposableArrows Abelian

include hS₁ hS₂ in
private lemma mono_homologyMap_τ₂ (j : ι)
    (h₀ : ∀ i, c.Rel i j → Epi (HomologicalComplex.homologyMap φ.τ₃ i))
    (h₁ : Mono (HomologicalComplex.homologyMap φ.τ₁ j))
    (h₃ : Mono (HomologicalComplex.homologyMap φ.τ₃ j)) :
    Mono (HomologicalComplex.homologyMap φ.τ₂ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    exact mono_of_epi_of_mono_of_mono'' (k := 2) (by lia)
      (composableArrows₅_exact hS₁ i j hij)
      (composableArrows₅_exact hS₂ i j hij)
      (mapComposableArrows₅ φ hS₁ hS₂ i j hij)
      2 3 4 5 rfl rfl rfl rfl
      (h₀ i hij) h₁ h₃
  · have := hS₂.mono_f
    have hmono : Mono (HomologicalComplex.homologyMap S₂.f j) :=
      HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S₂.f j (by simpa using hj)
    exact mono_of_mono_of_mono_of_mono (mapComposableArrows₂ φ j)
      (composableArrows₂_exact hS₁ j) hmono h₁ h₃

include hS₁ hS₂ in
private lemma epi_homologyMap_τ₂ (i : ι)
    (h₀ : Epi (HomologicalComplex.homologyMap φ.τ₁ i))
    (h₂ : Epi (HomologicalComplex.homologyMap φ.τ₃ i))
    (h₃ : ∀ j, c.Rel i j → Mono (HomologicalComplex.homologyMap φ.τ₁ j)) :
    Epi (HomologicalComplex.homologyMap φ.τ₂ i) := by
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    exact epi_of_epi_of_epi_of_mono'' (k := 0) (by lia)
      (composableArrows₅_exact hS₁ i j hij)
      (composableArrows₅_exact hS₂ i j hij)
      (mapComposableArrows₅ φ hS₁ hS₂ i j hij)
      0 1 2 3 rfl rfl rfl rfl
      h₀ h₂ (h₃ j hij)
  · have := hS₁.epi_g
    have hepi : Epi (HomologicalComplex.homologyMap S₁.g i) :=
      HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S₁.g i (by simpa using hi)
    exact epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ i)
      (composableArrows₂_exact hS₂ i) hepi h₀ h₂

include hS₁ hS₂ in
private lemma isIso_homologyMap_τ₂ (i : ι)
    (h₀ : ∀ k, c.Rel k i → Epi (HomologicalComplex.homologyMap φ.τ₃ k))
    (h₁ : IsIso (HomologicalComplex.homologyMap φ.τ₁ i))
    (h₂ : IsIso (HomologicalComplex.homologyMap φ.τ₃ i))
    (h₃ : ∀ j, c.Rel i j → Mono (HomologicalComplex.homologyMap φ.τ₁ j)) :
    IsIso (HomologicalComplex.homologyMap φ.τ₂ i) := by
  have := mono_homologyMap_τ₂ φ hS₁ hS₂ i h₀ (IsIso.mono_of_iso _) (IsIso.mono_of_iso _)
  have := epi_homologyMap_τ₂ φ hS₁ hS₂ i (IsIso.epi_of_iso _) (IsIso.epi_of_iso _) h₃
  exact isIso_of_mono_of_epi _

include hS₁ hS₂ in
private lemma quasiIso_τ₂ (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_τ₂ φ hS₁ hS₂
  all_goals infer_instance

end HomologySequenceMiddle

section Excision

private lemma preservesPushouts_chainComplexFunctorObj
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C] [HasPushouts C] (R : C) :
    PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor.{u} C).obj R) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦ by
    have : PreservesColimitsOfShape WalkingSpan (sigmaConst.obj R) :=
      PreservesColimitsOfSize.preservesColimitsOfShape
    have : PreservesColimitsOfShape WalkingSpan
        ((evaluation _ _).obj (op ⦋n⦌) ⋙ sigmaConst.obj R) :=
      inferInstance
    exact preservesColimitsOfShape_of_natIso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
        simp [SSet.chainComplexFunctor, SimplicialObject.whiskering]) :
        ((evaluation _ _).obj (op ⦋n⦌) ⋙ sigmaConst.obj R) ≅
          ((SSet.chainComplexFunctor.{u} C).obj R ⋙ HomologicalComplex.eval C _ n))

/-- Applying `SSet.chainComplexFunctor` at `R` preserves pushout squares of simplicial sets. -/
public theorem isPushout_chainComplexMap_of_isPushout
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {A A' B B' : SSet.{u}} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'}
    (sq : IsPushout g f f' g') :
    IsPushout (SSet.chainComplexMap g R) (SSet.chainComplexMap f R)
      (SSet.chainComplexMap f' R) (SSet.chainComplexMap g' R) := by
  have : PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor.{u} C).obj R) :=
    preservesPushouts_chainComplexFunctorObj R
  exact sq.map ((SSet.chainComplexFunctor.{u} C).obj R)

private lemma isIso_sSetPair_chainComplexMap_of_isPushout
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {A A' B B' : SSet.{u}} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'}
    (sq : IsPushout g f f' g') [Mono f] [Mono f'] :
    IsIso (SSetPair.chainComplexMap (P := SSetPair.of f) (P' := SSetPair.of f')
      (SSetPair.homMk g g' sq.w) R) := by
  let P : SSetPair.{u} := SSetPair.of f
  let P' : SSetPair.{u} := SSetPair.of f'
  let φP : P ⟶ P' := SSetPair.homMk g g' sq.w
  have hPush : IsPushout (SSet.chainComplexMap P.hom R) (SSet.chainComplexMap φP.left R)
      (SSet.chainComplexMap φP.right R) (SSet.chainComplexMap P'.hom R) :=
    (isPushout_chainComplexMap_of_isPushout R sq).flip
  have : IsIso (cokernel.map _ _ _ _ hPush.w) := isIso_cokernel_map_of_isPushout hPush
  let e : P.chainComplex R ≅ cokernel (SSet.chainComplexMap P.hom R) :=
    (P.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso (colimit.isColimit _)
  let e' : P'.chainComplex R ≅ cokernel (SSet.chainComplexMap P'.hom R) :=
    (P'.isColimitCokernelCoforkChainComplex R).coconePointUniqueUpToIso (colimit.isColimit _)
  have he : P.chainComplexπ R ≫ e.hom = cokernel.π (SSet.chainComplexMap P.hom R) :=
    (P.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) WalkingParallelPair.one
  have he' : P'.chainComplexπ R ≫ e'.hom = cokernel.π (SSet.chainComplexMap P'.hom R) :=
    (P'.isColimitCokernelCoforkChainComplex R).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit _) WalkingParallelPair.one
  have hnat : P.chainComplexπ R ≫ SSetPair.chainComplexMap φP R =
      SSet.chainComplexMap φP.right R ≫ P'.chainComplexπ R :=
    (((SSetPair.chainComplexFunctorπ C).app R).naturality φP).symm
  have hcomm : SSetPair.chainComplexMap φP R ≫ e'.hom = e.hom ≫ cokernel.map _ _ _ _ hPush.w := by
    apply (cancel_epi (P.chainComplexπ R)).1
    rw [← Category.assoc, hnat, Category.assoc, he', ← Category.assoc, he, cokernel.π_desc]
  have hfac : SSetPair.chainComplexMap φP R = e.hom ≫ cokernel.map _ _ _ _ hPush.w ≫ e'.inv := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfac]
  infer_instance

end Excision

public section Gluing

/-- Given a morphism of two pushout squares of simplicial sets, each attaching along a
monomorphism, if the three comparison maps on the input spans induce quasi-isomorphisms on
`SSet.chainComplexMap` with coefficients in `R`, then so does the induced comparison map on
the two pushouts. -/
theorem quasiIso_chainComplexMap_of_isPushout_map
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {A₁ A₁' B₁ B₁' A₂ A₂' B₂ B₂' : SSet.{u}}
    {f₁ : A₁ ⟶ A₁'} {g₁ : A₁ ⟶ B₁} {f₁' : B₁ ⟶ B₁'} {g₁' : A₁' ⟶ B₁'}
    {f₂ : A₂ ⟶ A₂'} {g₂ : A₂ ⟶ B₂} {f₂' : B₂ ⟶ B₂'} {g₂' : A₂' ⟶ B₂'}
    (sq₁ : IsPushout g₁ f₁ f₁' g₁') (sq₂ : IsPushout g₂ f₂ f₂' g₂')
    [Mono f₁] [Mono f₂]
    {α : A₁ ⟶ A₂} {α' : A₁' ⟶ A₂'} {β : B₁ ⟶ B₂} {β' : B₁' ⟶ B₂'}
    (hf : α ≫ f₂ = f₁ ≫ α') (hg : α ≫ g₂ = g₁ ≫ β)
    (hf' : β ≫ f₂' = f₁' ≫ β') (hg' : α' ≫ g₂' = g₁' ≫ β')
    [hα : QuasiIso (SSet.chainComplexMap α R)]
    [hα' : QuasiIso (SSet.chainComplexMap α' R)]
    [hβ : QuasiIso (SSet.chainComplexMap β R)] :
    QuasiIso (SSet.chainComplexMap β' R) := by
  have : Mono f₁' := MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := MorphismProperty.monomorphisms SSet.{u}) sq₁ inferInstance
  have : Mono f₂' := MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := MorphismProperty.monomorphisms SSet.{u}) sq₂ inferInstance
  let P₁ : SSetPair.{u} := SSetPair.of f₁
  let P₁' : SSetPair.{u} := SSetPair.of f₁'
  let P₂ : SSetPair.{u} := SSetPair.of f₂
  let P₂' : SSetPair.{u} := SSetPair.of f₂'
  let φ₁ : P₁ ⟶ P₁' := SSetPair.homMk g₁ g₁' sq₁.w
  let φ₂ : P₂ ⟶ P₂' := SSetPair.homMk g₂ g₂' sq₂.w
  let ψ : P₁ ⟶ P₂ := SSetPair.homMk α α' hf
  let ψ' : P₁' ⟶ P₂' := SSetPair.homMk β β' hf'
  have : IsIso (SSetPair.chainComplexMap φ₁ R) :=
    isIso_sSetPair_chainComplexMap_of_isPushout R sq₁
  have : IsIso (SSetPair.chainComplexMap φ₂ R) :=
    isIso_sSetPair_chainComplexMap_of_isPushout R sq₂
  let mapSES : P₁.chainComplexShortComplex R ⟶ P₂.chainComplexShortComplex R :=
    { τ₁ := SSet.chainComplexMap α R
      τ₂ := SSet.chainComplexMap α' R
      τ₃ := SSetPair.chainComplexMap ψ R
      comm₁₂ := by
        change SSet.chainComplexMap α R ≫ SSet.chainComplexMap f₂ R =
          SSet.chainComplexMap f₁ R ≫ SSet.chainComplexMap α' R
        rw [← Functor.map_comp, ← Functor.map_comp, hf]
      comm₂₃ := (((SSetPair.chainComplexFunctorπ C).app R).naturality ψ) }
  have hψ : QuasiIso (SSetPair.chainComplexMap ψ R) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ mapSES
      (P₁.shortExact_chainComplexShortComplex R)
      (P₂.shortExact_chainComplexShortComplex R)
      hα hα'
  have hsqPair : φ₁ ≫ ψ' = ψ ≫ φ₂ :=
    MorphismProperty.Arrow.Hom.ext hg.symm hg'.symm
  have hsqChain :
      SSetPair.chainComplexMap φ₁ R ≫ SSetPair.chainComplexMap ψ' R =
        SSetPair.chainComplexMap ψ R ≫ SSetPair.chainComplexMap φ₂ R := by
    rw [← Functor.map_comp, ← Functor.map_comp, hsqPair]
  have : QuasiIso (SSetPair.chainComplexMap φ₁ R ≫ SSetPair.chainComplexMap ψ' R) := by
    rw [hsqChain]
    infer_instance
  have hψ' : QuasiIso (SSetPair.chainComplexMap ψ' R) :=
    quasiIso_of_comp_left (SSetPair.chainComplexMap φ₁ R) (SSetPair.chainComplexMap ψ' R)
  let mapSES' : P₁'.chainComplexShortComplex R ⟶ P₂'.chainComplexShortComplex R :=
    { τ₁ := SSet.chainComplexMap β R
      τ₂ := SSet.chainComplexMap β' R
      τ₃ := SSetPair.chainComplexMap ψ' R
      comm₁₂ := by
        change SSet.chainComplexMap β R ≫ SSet.chainComplexMap f₂' R =
          SSet.chainComplexMap f₁' R ≫ SSet.chainComplexMap β' R
        rw [← Functor.map_comp, ← Functor.map_comp, hf']
      comm₂₃ := (((SSetPair.chainComplexFunctorπ C).app R).naturality ψ') }
  exact quasiIso_τ₂ mapSES'
    (P₁'.shortExact_chainComplexShortComplex R)
    (P₂'.shortExact_chainComplexShortComplex R)
    hβ hψ'

/-- Pushout-comparison form: `SSet.chainComplexMap (pushout.map ...)` is a quasi-isomorphism. -/
theorem quasiIso_chainComplexMap_pushoutMap
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {A₁ A₁' B₁ A₂ A₂' B₂ : SSet.{u}}
    {f₁ : A₁ ⟶ A₁'} {g₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ A₂'} {g₂ : A₂ ⟶ B₂}
    [Mono f₁] [Mono f₂]
    {α : A₁ ⟶ A₂} {α' : A₁' ⟶ A₂'} {β : B₁ ⟶ B₂}
    (hg : g₁ ≫ β = α ≫ g₂) (hf : f₁ ≫ α' = α ≫ f₂)
    [QuasiIso (SSet.chainComplexMap α R)]
    [QuasiIso (SSet.chainComplexMap α' R)]
    [QuasiIso (SSet.chainComplexMap β R)] :
    QuasiIso (SSet.chainComplexMap (pushout.map g₁ f₁ g₂ f₂ β α' α hg hf) R) :=
  quasiIso_chainComplexMap_of_isPushout_map R
    (IsPushout.of_hasPushout g₁ f₁) (IsPushout.of_hasPushout g₂ f₂)
    hf.symm hg.symm (by simp) (by simp)

/-- The chain map induced by `pushout.map` agrees with the actual pushout comparison morphism on
the pushout square of chain complexes. -/
theorem chainComplexMap_pushoutMap_eq_desc
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {A₁ A₁' B₁ A₂ A₂' B₂ : SSet.{u}}
    {f₁ : A₁ ⟶ A₁'} {g₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ A₂'} {g₂ : A₂ ⟶ B₂}
    {α : A₁ ⟶ A₂} {α' : A₁' ⟶ A₂'} {β : B₁ ⟶ B₂}
    (hg : g₁ ≫ β = α ≫ g₂) (hf : f₁ ≫ α' = α ≫ f₂) :
    SSet.chainComplexMap (pushout.map g₁ f₁ g₂ f₂ β α' α hg hf) R =
      (isPushout_chainComplexMap_of_isPushout R (IsPushout.of_hasPushout g₁ f₁)).desc
        (SSet.chainComplexMap β R ≫ SSet.chainComplexMap (pushout.inl g₂ f₂) R)
        (SSet.chainComplexMap α' R ≫ SSet.chainComplexMap (pushout.inr g₂ f₂) R)
        (by
          simp only [← Functor.map_comp_assoc, hg, hf]
          rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
            pushout.condition]) := by
  apply (isPushout_chainComplexMap_of_isPushout R (IsPushout.of_hasPushout g₁ f₁)).hom_ext
  · rw [IsPushout.inl_desc, ← Functor.map_comp, ← Functor.map_comp]
    simp [pushout.map]
  · rw [IsPushout.inr_desc, ← Functor.map_comp, ← Functor.map_comp]
    simp [pushout.map]

/-- Specialization of `quasiIso_chainComplexMap_of_isPushout_map` to a fixed module
`M : ModuleCat.{u} R` over a ring `R`. -/
theorem quasiIso_chainComplexMap_of_isPushout_map_module
    {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    {A₁ A₁' B₁ B₁' A₂ A₂' B₂ B₂' : SSet.{u}}
    {f₁ : A₁ ⟶ A₁'} {g₁ : A₁ ⟶ B₁} {f₁' : B₁ ⟶ B₁'} {g₁' : A₁' ⟶ B₁'}
    {f₂ : A₂ ⟶ A₂'} {g₂ : A₂ ⟶ B₂} {f₂' : B₂ ⟶ B₂'} {g₂' : A₂' ⟶ B₂'}
    (sq₁ : IsPushout g₁ f₁ f₁' g₁') (sq₂ : IsPushout g₂ f₂ f₂' g₂')
    [Mono f₁] [Mono f₂]
    {α : A₁ ⟶ A₂} {α' : A₁' ⟶ A₂'} {β : B₁ ⟶ B₂} {β' : B₁' ⟶ B₂'}
    (hf : α ≫ f₂ = f₁ ≫ α') (hg : α ≫ g₂ = g₁ ≫ β)
    (hf' : β ≫ f₂' = f₁' ≫ β') (hg' : α' ≫ g₂' = g₁' ≫ β')
    [QuasiIso (SSet.chainComplexMap α M)]
    [QuasiIso (SSet.chainComplexMap α' M)]
    [QuasiIso (SSet.chainComplexMap β M)] :
    QuasiIso (SSet.chainComplexMap β' M) :=
  quasiIso_chainComplexMap_of_isPushout_map M sq₁ sq₂ hf hg hf' hg'

/-- Specialization of `quasiIso_chainComplexMap_pushoutMap` to a fixed module
`M : ModuleCat.{u} R` over a ring `R`. -/
theorem quasiIso_chainComplexMap_pushoutMap_module
    {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    {A₁ A₁' B₁ A₂ A₂' B₂ : SSet.{u}}
    {f₁ : A₁ ⟶ A₁'} {g₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ A₂'} {g₂ : A₂ ⟶ B₂}
    [Mono f₁] [Mono f₂]
    {α : A₁ ⟶ A₂} {α' : A₁' ⟶ A₂'} {β : B₁ ⟶ B₂}
    (hg : g₁ ≫ β = α ≫ g₂) (hf : f₁ ≫ α' = α ≫ f₂)
    [QuasiIso (SSet.chainComplexMap α M)]
    [QuasiIso (SSet.chainComplexMap α' M)]
    [QuasiIso (SSet.chainComplexMap β M)] :
    QuasiIso (SSet.chainComplexMap (pushout.map g₁ f₁ g₂ f₂ β α' α hg hf) M) :=
  quasiIso_chainComplexMap_pushoutMap M hg hf

end Gluing

end LeanFormalizations.Topology.SimplicialHomologyGluing
