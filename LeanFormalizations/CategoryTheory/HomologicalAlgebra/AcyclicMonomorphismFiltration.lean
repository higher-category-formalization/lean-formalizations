/-
The diagram and interval restriction are adapted from Joël Riou's
Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives (2025),
released under the Apache License, Version 2.0.
-/
module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.AcyclicMonomorphismColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
public import Mathlib.Order.TransfiniteIteration

public section

open CategoryTheory Limits HomologicalComplex MorphismProperty

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Bounded-target members of the acyclic monomorphisms. -/
@[expose] def boundedAcyclicMonomorphisms (μ : Cardinal.{w}) : MorphismProperty (CochainComplex C ℤ) :=
  fun _ Y f ↦ acyclicMonomorphisms C f ∧ HasCardinalLT (Subobject Y) μ

namespace AcyclicMonomorphismFiltration

-- Each branch reuses the transfinite iteration API provided by the corresponding Mathlib pin.
section TransfiniteIteration

-- Only one branch of each pin-dependent tactic is meant to elaborate.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private noncomputable abbrev iterateSup {I J : Type*} [SupSet I] [LinearOrder J]
    [WellFoundedLT J] [SuccOrder J] (φ : I → I) (j : J) (i₀ : I) : I := by
  first
  | exact supTransfiniteIterate φ j i₀
  | exact transfiniteIterate φ j i₀

variable {I J : Type*} [LinearOrder J] [WellFoundedLT J] [SuccOrder J]
  (φ : I → I) (i₀ : I)

private theorem iterateSup_bot [SupSet I] [OrderBot J] :
    iterateSup φ (⊥ : J) i₀ = i₀ := by
  first
  | exact supTransfiniteIterate_bot φ i₀
  | exact transfiniteIterate_bot φ i₀

private theorem iterateSup_succ [SupSet I] (j : J) (hj : ¬ IsMax j) :
    iterateSup φ (Order.succ j) i₀ = φ (iterateSup φ j i₀) := by
  first
  | exact supTransfiniteIterate_succ_of_not_isMax φ i₀ hj
  | exact transfiniteIterate_succ φ i₀ j hj

private theorem iterateSup_limit [SupSet I] (j : J) (hj : Order.IsSuccLimit j) :
    iterateSup φ j i₀ = ⨆ k : Set.Iio j, iterateSup φ k.1 i₀ := by
  first
  | exact supTransfiniteIterate_limit φ i₀ hj
  | exact transfiniteIterate_limit φ i₀ j hj

private theorem iterateSup_monotone [CompleteLattice I] [OrderBot J] (hφ : ∀ i, i ≤ φ i) :
    Monotone (fun j : J ↦ iterateSup φ j i₀) := by
  first
  | exact supTransfiniteIterate_monotone i₀ hφ
  | exact monotone_transfiniteIterate φ i₀ hφ

private theorem iterateSup_reachesTop [CompleteLattice I] [OrderBot J]
    (hφ : ∀ i ≠ (⊤ : I), i < φ i) (hTop : φ ⊤ = ⊤)
    (hNotInj : ¬ Function.Injective (fun j : J ↦ iterateSup φ j i₀)) :
    ∃ j : J, iterateSup φ j i₀ = ⊤ := by
  first
  | exact top_mem_range_supTransfiniteIterate hφ hTop hNotInj
  | exact top_mem_range_transfiniteIterate φ i₀ hφ hTop hNotInj

end TransfiniteIteration

variable {μ : Cardinal.{w}}
abbrev cell (μ : Cardinal.{w}) : MorphismProperty (CochainComplex C ℤ) :=
  (boundedAcyclicMonomorphisms μ).pushouts ⊔ isomorphisms _

variable {X : CochainComplex C ℤ}

variable (step : ∀ A : Subobject X, A ≠ ⊤ → QuasiIso A.arrow →
  ∃ (A' : Subobject X) (h : A < A'), cell (C := C) μ (Subobject.ofLE A A' h.le))

open scoped Classical in
private noncomputable def enlarge (A : Subobject X) : Subobject X :=
  if h : A ≠ ⊤ ∧ QuasiIso A.arrow then (step A h.1 h.2).choose else ⊤

private theorem lt_enlarge (A : Subobject X) (hA : A ≠ ⊤) : A < enlarge step A := by
  classical
  unfold enlarge
  split_ifs with h
  · exact (step A h.1 h.2).choose_spec.choose
  · exact lt_top_iff_ne_top.mpr hA

private theorem le_enlarge (A : Subobject X) : A ≤ enlarge step A := by
  by_cases h : A = ⊤
  · simp [h, enlarge]
  · exact (lt_enlarge step A h).le

private theorem cell_le_acyclicMonomorphisms :
    cell (C := C) μ ≤ acyclicMonomorphisms C := by
  apply sup_le
  · rw [pushouts_le_iff]
    exact fun _ _ _ hf ↦ hf.1
  · exact isomorphisms_le_of_containsIdentities _

private theorem cell_ofLE_eq {A B D : Subobject X} (e : B = D)
    (h : A ≤ B) (h' : A ≤ D) :
    cell (C := C) μ (Subobject.ofLE A B h) ↔ cell (C := C) μ (Subobject.ofLE A D h') := by
  subst D
  rfl

private theorem cell_enlarge (A : Subobject X) (hA : QuasiIso A.arrow) :
    cell (C := C) μ (Subobject.ofLE A (enlarge step A) (le_enlarge step A)) := by
  classical
  by_cases h : A = ⊤
  · subst A
    have htop : enlarge step ⊤ = ⊤ := by simp [enlarge]
    apply (cell_ofLE_eq htop _ le_rfl).2
    rw [Subobject.ofLE_refl]
    exact Or.inr (show IsIso (𝟙 ((⊤ : Subobject X) : CochainComplex C ℤ)) from inferInstance)
  · have he : enlarge step A = (step A h hA).choose := by simp [enlarge, h, hA]
    exact (cell_ofLE_eq he _ _).2 (step A h hA).choose_spec.choose_spec

variable [IsGrothendieckAbelian.{w} C]

private theorem cell_transition {J : Type w} [LinearOrder J] [WellFoundedLT J] [SuccOrder J]
    {A₀ : Subobject X} {n m : J} (he : m = Order.succ n) (hn : ¬ IsMax n)
    (h : iterateSup (enlarge step) n A₀ ≤ iterateSup (enlarge step) m A₀)
    (hq : QuasiIso (iterateSup (enlarge step) n A₀).arrow) :
    cell (C := C) μ (Subobject.ofLE _ _ h) := by
  let A := iterateSup (enlarge step) n A₀
  have htarget : iterateSup (enlarge step) m A₀ = enlarge step A :=
    he.symm ▸ iterateSup_succ _ _ _ hn
  have transport (B : Subobject X) (hB : B = enlarge step A) (hle : A ≤ B) :
      cell (C := C) μ (Subobject.ofLE A B hle) := by
    subst B
    exact cell_enlarge step A hq
  exact transport _ htarget h

variable (A₀ : Subobject X) (J : Type w) [LinearOrder J] [WellFoundedLT J] [OrderBot J] [SuccOrder J]

private noncomputable def diagramOver : J ⥤ MonoOver X where
  obj j := MonoOver.mk (iterateSup (enlarge step) j A₀).arrow
  map f := MonoOver.homMk (Subobject.ofLE _ _
    (iterateSup_monotone _ _ (le_enlarge step) (leOfHom f)))

private noncomputable abbrev diagram : J ⥤ CochainComplex C ℤ :=
  diagramOver step A₀ J ⋙ MonoOver.forget _ ⋙ Over.forget _

set_option backward.defeqAttrib.useBackward true in
private instance : (diagram step A₀ J).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    have := hm.nonempty_Iio.to_subtype
    let c := (Set.principalSegIio m).cocone (diagramOver step A₀ J ⋙ MonoOver.forget _)
    have : Mono c.pt.hom := by dsimp [c, diagramOver]; infer_instance
    apply IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup
      ((Set.principalSegIio m).monotone.functor ⋙ diagramOver step A₀ J) c
    dsimp [c, diagramOver]
    simp only [Subobject.mk_arrow]
    exact iterateSup_limit (enlarge step) A₀ m hm⟩

private theorem arrowAt_quasiIso
    (h₀ : QuasiIso A₀.arrow) (j : J) :
    QuasiIso (iterateSup (enlarge step) j A₀).arrow := by
  let F := diagram step A₀ J
  have hbot : QuasiIso (iterateSup (enlarge step) (⊥ : J) A₀).arrow :=
    (congrArg (fun B : Subobject X ↦ QuasiIso B.arrow) (iterateSup_bot _ _)).mpr h₀
  have hb : ∀ j : J, acyclicMonomorphisms C (F.map (homOfLE bot_le : ⊥ ⟶ j)) := by
    intro j
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      obtain rfl := hj.eq_bot
      simpa using (acyclicMonomorphisms C).id_mem (F.obj ⊥)
    | succ j hj ih =>
      have hqj : QuasiIso (F.map (homOfLE bot_le : ⊥ ⟶ j)) := ((acyclicMonomorphisms_iff C _).1 ih).2
      have hh : QuasiIso (iterateSup (enlarge step) j A₀).arrow :=
        (quasiIso_iff_comp_left (F.map (homOfLE bot_le : ⊥ ⟶ j)) _).1 (by
          change QuasiIso (Subobject.ofLE _ _ _ ≫ _)
          rw [Subobject.ofLE_arrow]
          exact hbot)
      rw [← homOfLE_comp bot_le (Order.le_succ j), F.map_comp]
      apply (acyclicMonomorphisms C).comp_mem _ _ ih
      apply cell_le_acyclicMonomorphisms (μ := μ)
      exact cell_transition step rfl hj (iterateSup_monotone _ _ (le_enlarge step)
        (Order.le_succ j)) hh
    | isSuccLimit j hj ih =>
      let : OrderBot (Set.Iio j) :=
        { bot := ⟨⊥, Order.IsSuccLimit.bot_lt hj⟩
          bot_le _ := bot_le }
      exact MorphismProperty.colimitsOfShape_le _
        (.of_isColimit (F.isColimitOfIsWellOrderContinuous j hj) (fun k ↦ ih _ k.2))
  have : QuasiIso (F.map (homOfLE bot_le : ⊥ ⟶ j)) := ((acyclicMonomorphisms_iff C _).1 (hb j)).2
  apply (quasiIso_iff_comp_left (F.map (homOfLE bot_le : ⊥ ⟶ j)) _).1
  change QuasiIso (Subobject.ofLE _ _ _ ≫ _)
  rw [Subobject.ofLE_arrow]
  exact hbot

set_option backward.defeqAttrib.useBackward true in
private noncomputable def compositeFromBot (h₀ : QuasiIso A₀.arrow)
    (j : J) : (cell (C := C) μ).TransfiniteCompositionOfShape (Set.Iic j)
      ((diagram step A₀ J).map (homOfLE bot_le : ⊥ ⟶ j)) where
  F := (Set.initialSegIic j).monotone.functor ⋙ diagram step A₀ J
  isoBot := Iso.refl _
  incl :=
    { app k := (diagram step A₀ J).map (homOfLE k.2)
      naturality k k' h := by
        let F := diagram step A₀ J
        change F.map (homOfLE (leOfHom h) : k.1 ⟶ k'.1) ≫ F.map (homOfLE k'.2) =
          F.map (homOfLE k.2) ≫ 𝟙 _
        rw [← F.map_comp, Category.comp_id]
        rfl }
  isColimit := colimitOfDiagramTerminal isTerminalTop _
  map_mem k hk := by
    have he : ((Order.succ k : Set.Iic j) : J) = Order.succ k.1 := by
      rw [Set.Iic.succ_eq_of_not_isMax hk]
    exact cell_transition step he (Set.not_isMax_coe _ hk)
      (iterateSup_monotone _ _ (le_enlarge step) (Order.le_succ k))
      (arrowAt_quasiIso step A₀ J h₀ k.1)

include step in
/-- Under the strict enlargement property, a monomorphic quasi-isomorphism is a
transfinite composition of the bounded pushout cells and isomorphisms. -/
theorem transfiniteComposition_of_enlargement
    {A : CochainComplex C ℤ} (f : A ⟶ X) [Mono f] (hf : QuasiIso f) :
    (cell (C := C) μ).transfiniteCompositions.{w} f := by
  let κ := Order.succ (Cardinal.mk (Shrink.{w} (Subobject X)))
  have hκ : HasCardinalLT (Subobject X) (Cardinal.mk κ.ord.ToType) :=
    lt_of_lt_of_le (Order.lt_succ _) (by simp [κ])
  have : Nonempty κ.ord.ToType := by simp [κ]
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  obtain ⟨j, hj⟩ : ∃ j : κ.ord.ToType, iterateSup (enlarge step) j (Subobject.mk f) = ⊤ :=
    iterateSup_reachesTop _ _ (lt_enlarge step) (by simp [enlarge])
      (fun h ↦ by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκ.of_injective _ h)
  have h₀ : QuasiIso (Subobject.mk f).arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk f]
    exact (quasiIso_iff_comp_left _ _).2 hf
  let t := iterateSup (enlarge step) j (Subobject.mk f)
  have ht : IsIso t.arrow := (Subobject.isIso_arrow_iff_eq_top t).2 hj
  apply transfiniteCompositionsOfShape_le_transfiniteCompositions _ (Set.Iic j)
  refine ⟨(compositeFromBot step (Subobject.mk f) κ.ord.ToType h₀ j).ofArrowIso ?_⟩
  refine Arrow.isoMk ((Subobject.isoOfEq _ _ (iterateSup_bot _ _) ≪≫
    Subobject.underlyingIso f)) (@asIso _ _ _ _ t.arrow ht) ?_
  dsimp [diagramOver, MonoOver.forget]
  rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  change (Subobject.isoOfEq _ _ (iterateSup_bot _ _)).hom ≫ (Subobject.mk f).arrow =
    Subobject.ofLE _ t _ ≫ t.arrow
  rw [Subobject.ofLE_arrow]
  exact Subobject.ofLE_arrow _

end AcyclicMonomorphismFiltration

#print axioms AcyclicMonomorphismFiltration.transfiniteComposition_of_enlargement

end LeanFormalizations.HomologicalAlgebra
