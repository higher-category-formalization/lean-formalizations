module

public import LeanFormalizations.Quasicategories.StrictExtensionContinuity
public import LeanFormalizations.Quasicategories.InverseKanHomotopyInvariance
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous

/-!
# Well-ordered strict enriched cell extensions

For a well-order-continuous enriched diagram whose successors attach one
walking arrow along a monomorphism of forward homs, the prescribed strict
relative extension diagram is an inverse Kan diagram with fibrational
matching maps. Actual target comparison is homotopy invertible at every
stage by well-ordered induction: the original source is terminal as an
extension problem, a successor uses the original coefficient pullback, and
a limit uses the original strict extension continuity and the well-founded
inverse Kan comparison. This is the fixed-label simplicial-enrichment part
of the corrected relative-cell argument for HTT A.3.2.24, printed p. 868.
-/

public section

open CategoryTheory Limits EnrichedCategory Opposite HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w v' w'

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R A B C D : SCat.{u}} {kA : R ⟶ A} {kB : R ⟶ B} {p : C ⟶ D}
  {φA : A → C} {φB : B → C}

/-- A relative boundary is determined by the two prescribed functors. -/
theorem relativeBoundary_ext {k : R ⟶ A} {φ : A → C} {b b' : RelativeBoundary k p φ}
    (ho : b.old = b'.old) (hl : b.lower = b'.lower) : b = b' := by
  cases b
  cases b'
  cases ho
  cases hl
  rfl

/-- Restriction along an isomorphism of sources, with compatible relative
boundary data and object labels, is an isomorphism of strict extension spaces. -/
theorem strictSourceMap_isIso (f : A ⟶ B) [IsIso f] (bA : RelativeBoundary kA p φA)
    (bB : RelativeBoundary kB p φB) (hφ : φB ∘ f.obj = φA) (hk : kA ≫ f = kB)
    (ho : bA.old = bB.old) (hl : bA.lower = f ≫ bB.lower) :
    IsIso (strictSourceMap f bA bB hφ hk ho hl) := by
  have hφ' : φA ∘ (inv f).obj = φB :=
    (congrArg (· ∘ (inv f).obj) hφ.symm).trans
      (congrArg (fun q : B ⟶ B ↦ φB ∘ q.obj) (IsIso.inv_hom_id f))
  have hk' : kB ≫ inv f = kA := by rw [← hk, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hl' : bB.lower = inv f ≫ bA.lower := by rw [hl, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  let s := strictSourceMap (inv f) bB bA hφ' hk' ho.symm hl'
  refine ⟨⟨s, ?_, ?_⟩⟩
  · apply strictExtension_hom_ext
    simp only [s, Category.assoc, strictSourceMap_forget, strictSourceMap_forget_assoc, Category.id_comp]
    rw [restriction_comp]
    have e := restriction_congr (IsIso.inv_hom_id f) (φ := φB) (ψ := φB)
      ((congrArg (· ∘ (inv f).obj) hφ).trans hφ') rfl
    rw [e, restriction_id, Category.comp_id]
  · apply strictExtension_hom_ext
    simp only [s, Category.assoc, strictSourceMap_forget, strictSourceMap_forget_assoc, Category.id_comp]
    rw [restriction_comp]
    have e := restriction_congr (IsIso.hom_inv_id f) (φ := φA) (ψ := φA)
      ((congrArg (· ∘ f.obj) hφ').trans hφ) rfl
    rw [e, restriction_id, Category.comp_id]

/-- At the original source, up to its supplied isomorphism, compatible strict
data give a terminal extension space. -/
def strictIsoSourceIsTerminal {k : R ⟶ A} [IsIso k] {φ : A → C}
    (b : RelativeBoundary k p φ) (h : b.old ≫ p = k ≫ b.lower) : IsTerminal (strictExtensionSpace b) := by
  let b₀ : RelativeBoundary (𝟙 R) p (φ ∘ k.obj) :=
    { old := b.old
      old_obj := b.old_obj
      lower := k ≫ b.lower
      lower_obj := congrArg (· ∘ k.obj) b.lower_obj }
  let m := strictSourceMap k b₀ b rfl (Category.id_comp k) rfl rfl
  let _ : IsIso m := strictSourceMap_isIso k b₀ b rfl (Category.id_comp k) rfl rfl
  exact (strictIdentityIsTerminal b₀ h).ofIso (asIso m).symm

section SingleCell

variable {K L : SSet.{u}} {r : K ⟶ L} {g : asSCat K ⟶ A} {i : asSCat L ⟶ B} {f : A ⟶ B}
  (h : IsPushout (walkingSimplicialArrow.map r) g i f)
  (bA : RelativeBoundary kA p φA) (bB : RelativeBoundary kB p φB)
  (hφ : φB ∘ f.obj = φA) (hk : kA ≫ f = kB) (ho : bA.old = bB.old) (hl : bA.lower = f ≫ bB.lower)

include h in
/-- Fibration of the actual restriction at a walking-arrow cell, for any
equal prescribed stage labels and old and lower functors. -/
theorem strictSourceMap_walking_fibration [Mono r] [Fibration (cellHomMap p (φB ∘ i.obj))] :
    Fibration (strictSourceMap f bA bB hφ hk ho hl) := by
  subst kB
  subst φA
  have hb : bA = shrinkBoundary f bB := relativeBoundary_ext ho hl
  subst bA
  rw [strictSourceMap_stage]
  exact walkingStage_fibration h bB

section Comparison

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')
  (bA' : RelativeBoundary kA p' (u₀.obj ∘ φA)) (bB' : RelativeBoundary kB p' (u₀.obj ∘ φB))
  (hoA : bA'.old = bA.old ≫ u₀) (hlA : bA'.lower = bA.lower ≫ v₀)
  (hoB : bB'.old = bB.old ≫ u₀) (hlB : bB'.lower = bB.lower ≫ v₀)

include h hφ hk ho hl in
/-- The actual old and new relative comparisons at a supplied walking-arrow
cell satisfy the successor homotopy-invariance theorem, allowing the original
diagram's prescribed compatible labels and functors. -/
theorem strictSourceMap_walking_inverse [Mono r]
    [Fibration (cellHomMap p (φB ∘ i.obj))] [Fibration (cellHomMap p' ((u₀.obj ∘ φB) ∘ i.obj))]
    [(φB (i.obj .source) ⟶[SSet] φB (i.obj .target)).KanComplex]
    [(p.obj (φB (i.obj .source)) ⟶[SSet] p.obj (φB (i.obj .target))).KanComplex]
    [(u₀.obj (φB (i.obj .source)) ⟶[SSet] u₀.obj (φB (i.obj .target))).KanComplex]
    [(p'.obj (u₀.obj (φB (i.obj .source))) ⟶[SSet] p'.obj (u₀.obj (φB (i.obj .target)))).KanComplex]
    [hOldKan : (strictExtensionSpace bA).KanComplex] [hOldKan' : (strictExtensionSpace bA').KanComplex]
    (hOld : HasSimplicialHomotopyInverse (strictTargetMap w bA bA' hoA hlA))
    (hUpper : HasSimplicialHomotopyInverse (u₀.map (φB (i.obj .source)) (φB (i.obj .target))))
    (hLower : HasSimplicialHomotopyInverse (targetHomMap w (φB (i.obj .source)) (φB (i.obj .target)))) :
    HasSimplicialHomotopyInverse (strictTargetMap w bB bB' hoB hlB) := by
  subst kB
  subst φA
  have hb : bA = shrinkBoundary f bB := relativeBoundary_ext ho hl
  subst bA
  have hb' : bA' = shrinkBoundary f bB' := relativeBoundary_ext (hoA.trans hoB.symm) (by
    change bA'.lower = f ≫ bB'.lower
    rw [hlA, hlB, hl, Category.assoc])
  have hKanA' : (strictExtensionSpace (shrinkBoundary f bB')).KanComplex :=
    hb' ▸ (inferInstance : (strictExtensionSpace bA').KanComplex)
  subst bA'
  let _ := hKanA'
  exact walkingTarget_inverse w h bB bB' hoB hlB hOld hUpper hLower

end Comparison
end SingleCell

section Whisker

variable {J : Type w} [Category.{v} J] {F : J ⥤ SCat.{u}} (d : RelativeBoundaryDiagram F R p)
  {I : Type w'} [Category.{v'} I] (G : I ⥤ J)

namespace RelativeBoundaryDiagram

/-- Restrict all the prescribed boundary data to the original subdiagram
selected by a functor. -/
@[expose] def whisker : RelativeBoundaryDiagram (G ⋙ F) R p where
  source :=
    { app := fun j ↦ d.source.app (G.obj j)
      naturality := fun {j k} a ↦ by
        change 𝟙 R ≫ d.source.app (G.obj k) = _
        rw [Category.id_comp]
        exact (d.source_comp (G.map a)).symm }
  labels j := d.labels (G.obj j)
  labels_comp a := d.labels_comp (G.map a)
  old := d.old
  old_obj j := d.old_obj (G.obj j)
  lower :=
    { app := fun j ↦ d.lower.app (G.obj j)
      naturality := fun {j k} a ↦ by
        change _ = d.lower.app (G.obj j) ≫ 𝟙 D
        exact (d.lower_comp (G.map a)).trans (Category.comp_id _).symm }
  lower_obj j := d.lower_obj (G.obj j)

/-- The inverse extension diagram of the restricted boundary data is the
restriction of the original inverse extension diagram. -/
theorem inverseDiagram_whisker : (d.whisker G).inverseDiagram = G.op ⋙ d.inverseDiagram := rfl

/-- Prescribed compatibility remains compatible after restricting the original
cocone to a subdiagram. -/
theorem CompatibleCocone.whisker {c : Cocone F} {k : R ⟶ c.pt} {φ : c.pt → C}
    {b : RelativeBoundary k p φ} (q : d.CompatibleCocone c b) :
    (d.whisker G).CompatibleCocone (c.whisker G) b where
  source j := q.source (G.obj j)
  labels j := q.labels (G.obj j)
  old := q.old
  lower j := q.lower (G.obj j)

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')

/-- Restricting the actual stagewise comparison gives the comparison of the
restricted relative diagram. -/
theorem inverseTargetMap_whisker : (d.whisker G).inverseTargetMap w =
    Functor.whiskerLeft G.op (d.inverseTargetMap w) := rfl

end RelativeBoundaryDiagram
end Whisker

section Matching

open InverseLimitMatching

variable {J : Type w} [LinearOrder J] [OrderBot J] [HasLimitsOfSize.{w,w} SSet.{u}]

/-- At the bottom index the actual matching target is terminal. -/
def matchingBotIsTerminal (E : Jᵒᵖ ⥤ SSet.{u}) : IsTerminal (matchingObject E (⊥ : J)) := by
  let _ : IsEmpty ((Set.Iio (⊥ : J))ᵒᵖ) := ⟨fun k ↦ (not_lt_bot k.unop.property).elim⟩
  exact (isLimitEquivIsTerminalOfIsEmpty SSet.{u} (limit.cone (restrict E (Set.Iio ⊥)))).1
    (limit.isLimit (restrict E (Set.Iio ⊥)))

/-- A Kan value at the bottom has a fibrational original matching map. -/
theorem matchingMap_bot_fibration (E : Jᵒᵖ ⥤ SSet.{u}) [(E.obj (op (⊥ : J))).KanComplex] :
    Fibration (matchingMap E ⊥) :=
  (isFibrant_iff_of_isTerminal (matchingMap E ⊥) (matchingBotIsTerminal E)).1 inferInstance

variable [SuccOrder J]

/-- The largest predecessor at a genuine successor gives an initial object
of its inverse matching index category. -/
def successorPredecessorIsInitial (j : J) (hj : ¬ IsMax j) :
    CategoryTheory.Limits.IsInitial (op (⟨j, Order.lt_succ_of_not_isMax hj⟩ : Set.Iio (Order.succ j))) :=
  CategoryTheory.Limits.IsInitial.ofUniqueHom (fun k ↦ (homOfLE (show k.unop.val ≤ j from
    (Order.lt_succ_iff_of_not_isMax hj).mp k.unop.property)).op)
    (fun _ _ ↦ Subsingleton.elim _ _)

omit [OrderBot J] in
/-- At a genuine successor, the original earlier matching limit projects
isomorphically to the preceding value of the inverse diagram. -/
theorem successorMatchingProjection_isIso (E : Jᵒᵖ ⥤ SSet.{u}) (j : J) (hj : ¬ IsMax j) :
    IsIso (limit.π (restrict E (Set.Iio (Order.succ j))) (op ⟨j, Order.lt_succ_of_not_isMax hj⟩)) :=
  (limit.isLimit _).isIso_π_app_of_isInitial _ (successorPredecessorIsInitial j hj)

omit [OrderBot J] in
/-- The actual matching map at a genuine successor is fibrational whenever
the immediate original inverse restriction is fibrational. -/
theorem matchingMap_succ_fibration (E : Jᵒᵖ ⥤ SSet.{u}) (j : J) (hj : ¬ IsMax j)
    [Fibration (E.map (homOfLE (Order.le_succ j)).op)] : Fibration (matchingMap E (Order.succ j)) := by
  let π := limit.π (restrict E (Set.Iio (Order.succ j))) (op ⟨j, Order.lt_succ_of_not_isMax hj⟩)
  let _ : IsIso π := successorMatchingProjection_isIso E j hj
  have h : matchingMap E (Order.succ j) = E.map (homOfLE (Order.le_succ j)).op ≫ inv π := by
    apply (cancel_mono π).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact matchingMap_π E _ _
  rw [h]
  infer_instance

end Matching

section LimitStage

open InverseLimitMatching

variable {J : Type w} [LinearOrder J] [OrderBot J] [HasLimitsOfSize.{w,w} SSet.{u}]
  {F : J ⥤ SCat.{u}} (d : RelativeBoundaryDiagram F R p)

namespace RelativeBoundaryDiagram

/-- The actual earlier boundary data at a given stage. -/
abbrev predecessors (j : J) := d.whisker (Set.principalSegIio j).monotone.functor

omit [OrderBot J] [HasLimitsOfSize.{w,w} SSet.{u}] in
/-- The original boundary at a stage is compatible with the earlier enriched
cocone and its persistent source and lower labels. -/
theorem predecessors_compatible (j : J) : (d.predecessors j).CompatibleCocone
    ((Set.principalSegIio j).cocone F) (d.boundary j) where
  source k := d.source_comp (homOfLE k.property.le)
  labels k := d.labels_comp (homOfLE k.property.le)
  old := rfl
  lower k := (d.lower_comp (homOfLE k.property.le)).symm

/-- At a nonminimal limit of a well-order-continuous enriched diagram, the
actual strict-extension matching map is an isomorphism, not merely a weak
comparison with a freely chosen limit. -/
theorem matchingMap_isIso_at_limit [F.IsWellOrderContinuous] (j : J) (hj : Order.IsSuccLimit j) :
    IsIso (matchingMap d.inverseDiagram j) := by
  let _ : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
  let q := d.predecessors_compatible j
  let hc := F.isColimitOfIsWellOrderContinuous j hj
  let e := (d.predecessors j).extensionLimitIso q hc
  have he : e.hom = matchingMap d.inverseDiagram j := by
    apply limit.hom_ext
    intro k
    rw [extensionLimitIso_hom_π]
    change _ = matchingMap d.inverseDiagram j ≫ limit.π (restrict d.inverseDiagram (Set.Iio j)) k
    rw [matchingMap_π]
    rfl
  exact he ▸ e.isIso_hom

end RelativeBoundaryDiagram
end LimitStage

/-- A single walking-arrow cell attachment along a monomorphism of forward
simplicial homs, including its actual enriched pushout square. -/
@[expose] def IsWalkingArrowAttachment (f : A ⟶ B) : Prop :=
  ∃ (K L : SSet.{u}) (r : K ⟶ L) (g : asSCat K ⟶ A) (i : asSCat L ⟶ B),
    Mono r ∧ IsPushout (walkingSimplicialArrow.map r) g i f

section Induction

open InverseLimitMatching

variable {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  [HasLimitsOfSize.{w,w} SSet.{u}] {F : J ⥤ SCat.{u}} (d : RelativeBoundaryDiagram F R p)
  {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')

namespace RelativeBoundaryDiagram

/-- The induction invariant at a stage: two Kan extension spaces, their actual
fibrational matching maps and the actual homotopy-invertible comparison. -/
structure StageComparison (j : J) : Prop where
  sourceKan : (d.inverseDiagram.obj (op j)).KanComplex
  targetKan : ((d.targetDiagram w).inverseDiagram.obj (op j)).KanComplex
  sourceMatching : Fibration (matchingMap d.inverseDiagram j)
  targetMatching : Fibration (matchingMap (d.targetDiagram w).inverseDiagram j)
  inverse : HasSimplicialHomotopyInverse ((d.inverseTargetMap w).app (op j))

omit [HasLimitsOfSize.{w,w} SSet.{u}] in
private theorem kanOfTerminal {X : SSet.{u}} (h : IsTerminal X) : X.KanComplex :=
  (isFibrant_iff_of_isTerminal (𝟙 X) h).2 inferInstance

omit [SuccOrder J] [WellFoundedLT J] in
/-- The original compatible extension problem at the bottom is terminal on
both sides, including when the original source leg is only an isomorphism. -/
theorem bottomComparison [IsIso (d.source.app ⊥)] (hbot : d.old ≫ p = d.source.app ⊥ ≫ d.lower.app ⊥) :
    d.StageComparison w ⊥ := by
  let h₁ := strictIsoSourceIsTerminal (d.boundary ⊥) hbot
  have he : (d.targetDiagram w).old ≫ p' =
      (d.targetDiagram w).source.app ⊥ ≫ (d.targetDiagram w).lower.app ⊥ := by
    change (d.old ≫ u₀) ≫ p' = d.source.app ⊥ ≫ (d.lower.app ⊥ ≫ v₀)
    rw [Category.assoc, ← w.w, ← Category.assoc, hbot, Category.assoc]
  let _ : IsIso ((d.targetDiagram w).source.app ⊥) := inferInstanceAs (IsIso (d.source.app ⊥))
  let h₂ := strictIsoSourceIsTerminal ((d.targetDiagram w).boundary ⊥) he
  let _ : (d.inverseDiagram.obj (op (⊥ : J))).KanComplex := kanOfTerminal h₁
  let _ : ((d.targetDiagram w).inverseDiagram.obj (op (⊥ : J))).KanComplex := kanOfTerminal h₂
  let _ : IsIso ((d.inverseTargetMap w).app (op (⊥ : J))) := isIso_of_isTerminal h₁ h₂ _
  exact ⟨inferInstance, inferInstance, matchingMap_bot_fibration _, matchingMap_bot_fibration _,
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)⟩

/-- Homwise Kan and fibration data, and the actual upper and lower homotopy
comparisons of a commuting enriched target square. -/
structure LocalKanComparison : Prop where
  sourceKan : ∀ x y : C, (x ⟶[SSet] y).KanComplex
  lowerKan : ∀ x y : D, (x ⟶[SSet] y).KanComplex
  targetKan : ∀ x y : C', (x ⟶[SSet] y).KanComplex
  lowerTargetKan : ∀ x y : D', (x ⟶[SSet] y).KanComplex
  sourceFibration : ∀ x y : C, Fibration (p.map x y)
  targetFibration : ∀ x y : C', Fibration (p'.map x y)
  upperInverse : ∀ x y : C, HasSimplicialHomotopyInverse (u₀.map x y)
  lowerInverse : ∀ x y : C, HasSimplicialHomotopyInverse (targetHomMap w x y)

omit [OrderBot J] [WellFoundedLT J] in
/-- A genuine one-cell successor inherits all five induction properties from
the preceding original strict extension problem. -/
theorem successorComparison (j : J) (hj : ¬ IsMax j)
    (hCell : IsWalkingArrowAttachment (F.map (homOfLE (Order.le_succ j))))
    (localData : LocalKanComparison w) (prev : d.StageComparison w j) : d.StageComparison w (Order.succ j) := by
  obtain ⟨K, L, r, g, i, hr, h⟩ := hCell
  let _ : Mono r := hr
  let a : j ⟶ Order.succ j := homOfLE (Order.le_succ j)
  let d' := d.targetDiagram w
  let x := d.labels (Order.succ j) (i.obj .source)
  let y := d.labels (Order.succ j) (i.obj .target)
  let _ : Fibration (cellHomMap p (d.labels (Order.succ j) ∘ i.obj)) := localData.sourceFibration x y
  let _ : Fibration (cellHomMap p' (d'.labels (Order.succ j) ∘ i.obj)) :=
    localData.targetFibration (u₀.obj x) (u₀.obj y)
  let _ : Fibration (d.inverseDiagram.map a.op) := strictSourceMap_walking_fibration h
    (d.boundary j) (d.boundary (Order.succ j)) (d.labels_comp a) (d.source_comp a) rfl (d.lower_comp a).symm
  let _ : Fibration (d'.inverseDiagram.map a.op) := strictSourceMap_walking_fibration h
    (d'.boundary j) (d'.boundary (Order.succ j)) (d'.labels_comp a) (d'.source_comp a) rfl (d'.lower_comp a).symm
  let _ := prev.sourceKan
  let _ := prev.targetKan
  have hKan : (d.inverseDiagram.obj (op (Order.succ j))).KanComplex := isFibrant_of_fibration (d.inverseDiagram.map a.op)
  have hKan' : (d'.inverseDiagram.obj (op (Order.succ j))).KanComplex := isFibrant_of_fibration (d'.inverseDiagram.map a.op)
  let _ : (strictExtensionSpace (d.boundary j)).KanComplex := prev.sourceKan
  let _ : (strictExtensionSpace (d'.boundary j)).KanComplex := prev.targetKan
  let _ : (x ⟶[SSet] y).KanComplex := localData.sourceKan x y
  let _ : (p.obj x ⟶[SSet] p.obj y).KanComplex := localData.lowerKan _ _
  let _ : (u₀.obj x ⟶[SSet] u₀.obj y).KanComplex := localData.targetKan _ _
  let _ : (p'.obj (u₀.obj x) ⟶[SSet] p'.obj (u₀.obj y)).KanComplex := localData.lowerTargetKan _ _
  let _ : Fibration (cellHomMap p' ((u₀.obj ∘ d.labels (Order.succ j)) ∘ i.obj)) :=
    localData.targetFibration (u₀.obj x) (u₀.obj y)
  have hInv : HasSimplicialHomotopyInverse ((d.inverseTargetMap w).app (op (Order.succ j))) :=
    strictSourceMap_walking_inverse h (d.boundary j) (d.boundary (Order.succ j))
      (d.labels_comp a) (d.source_comp a) rfl (d.lower_comp a).symm w
      (d'.boundary j) (d'.boundary (Order.succ j)) rfl rfl rfl rfl
      (hOldKan := prev.sourceKan) (hOldKan' := prev.targetKan) prev.inverse
      (localData.upperInverse x y) (localData.lowerInverse x y)
  exact ⟨hKan, hKan', matchingMap_succ_fibration _ j hj, matchingMap_succ_fibration _ j hj, hInv⟩

omit [HasLimitsOfSize.{w,w} SSet.{u}] in
/-- A comparison conjugated by two actual isomorphisms of Kan complexes has a
homotopy inverse whenever the compared map does. -/
private theorem inverse_of_comparisonIso {X Y X' Y' : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    (f : X ⟶ Y) (g : X' ⟶ Y') (e : X ≅ X') (e' : Y ≅ Y')
    (h : f ≫ e'.hom = e.hom ≫ g) (hg : HasSimplicialHomotopyInverse g) : HasSimplicialHomotopyInverse f := by
  have he : g ≫ e'.inv = e.inv ≫ f := by
    apply (cancel_epi e.hom).1
    calc
      _ = (e.hom ≫ g) ≫ e'.inv := (Category.assoc ..).symm
      _ = (f ≫ e'.hom) ≫ e'.inv := congrArg (· ≫ e'.inv) h.symm
      _ = f := by rw [Category.assoc, e'.hom_inv_id, Category.comp_id]
      _ = (𝟙 _) ≫ f := (Category.id_comp _).symm
      _ = (e.hom ≫ e.inv) ≫ f := congrArg (· ≫ f) e.hom_inv_id.symm
      _ = _ := Category.assoc ..
  exact hasSimplicialHomotopyInverse_of_iso_square g f e.inv e'.inv he hg

omit [SuccOrder J] in
/-- At a genuine limit, the actual matching maps are isomorphisms by strict
extension continuity. The earlier fibrational matching maps and comparison
then give the new Kan values and original homotopy-invertible comparison. -/
theorem limitComparison [F.IsWellOrderContinuous] (j : J) (hj : Order.IsSuccLimit j)
    (prev : ∀ k < j, d.StageComparison w k) : d.StageComparison w j := by
  let E := d.inverseDiagram
  let G := (d.targetDiagram w).inverseDiagram
  let η := d.inverseTargetMap w
  let _ : IsIso (matchingMap E j) := d.matchingMap_isIso_at_limit j hj
  let _ : IsIso (matchingMap G j) := (d.targetDiagram w).matchingMap_isIso_at_limit j hj
  let _ : (matchingObject E j).KanComplex :=
    kanComplex_limit_of_matchingFibrations E (isLowerSet_Iio j) (fun k hk ↦ (prev k hk).sourceMatching)
  let _ : (matchingObject G j).KanComplex :=
    kanComplex_limit_of_matchingFibrations G (isLowerSet_Iio j) (fun k hk ↦ (prev k hk).targetMatching)
  have hmf : Fibration (matchingMap E j) := inferInstance
  have hmg : Fibration (matchingMap G j) := inferInstance
  let _ := hmf
  let _ := hmg
  have hF : (E.obj (op j)).KanComplex := isFibrant_of_fibration (matchingMap E j)
  have hG : (G.obj (op j)).KanComplex := isFibrant_of_fibration (matchingMap G j)
  let _ := hF
  let _ := hG
  have hlim := hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams_on_lowerSet η (isLowerSet_Iio j)
    (fun k hk ↦ (prev k hk).sourceKan) (fun k hk ↦ (prev k hk).targetKan)
    (fun k hk ↦ (prev k hk).sourceMatching) (fun k hk ↦ (prev k hk).targetMatching)
    (fun k hk ↦ (prev k hk).inverse)
  have hInv : HasSimplicialHomotopyInverse (η.app (op j)) :=
    inverse_of_comparisonIso (η.app (op j)) (limMap (restrictMap η (Set.Iio j)))
      (asIso (matchingMap E j)) (asIso (matchingMap G j)) (matchingMap_naturality η j).symm hlim
  exact ⟨hF, hG, hmf, hmg, hInv⟩

/-- Bottom, actual successor comparisons and well-order continuity imply the
five comparison properties on the original strict extension diagram. The
successor proof may use any supplied cell attachment presentation. -/
theorem wellOrderedComparison_of_successor [F.IsWellOrderContinuous] [IsIso (d.source.app ⊥)]
    (hbot : d.old ≫ p = d.source.app ⊥ ≫ d.lower.app ⊥)
    (hsucc : ∀ j : J, ¬ IsMax j → d.StageComparison w j → d.StageComparison w (Order.succ j))
    (j : J) : d.StageComparison w j := by
  refine SuccOrder.limitRecOn (motive := fun j ↦ d.StageComparison w j) j ?_ ?_ ?_
  · intro a ha
    have he : a = ⊥ := isMin_iff_eq_bot.mp ha
    subst a
    exact d.bottomComparison w hbot
  · exact hsucc
  · intro a ha ih
    exact d.limitComparison w a ha ih

/-- Well-ordered induction on the original relative extension diagram of a
one-cell-at-a-time enriched presentation. The actual matching maps and target
comparison at each stage satisfy the five Kan comparison properties. -/
theorem wellOrderedComparison [F.IsWellOrderContinuous] [IsIso (d.source.app ⊥)]
    (hbot : d.old ≫ p = d.source.app ⊥ ≫ d.lower.app ⊥)
    (hCell : ∀ j : J, ¬ IsMax j → IsWalkingArrowAttachment (F.map (homOfLE (Order.le_succ j))))
    (localData : LocalKanComparison w) (j : J) : d.StageComparison w j :=
  d.wellOrderedComparison_of_successor w hbot
    (fun a ha ih ↦ d.successorComparison w a ha (hCell a ha) localData ih) j

omit [OrderBot J] [SuccOrder J] in
/-- The original inverse limit comparison on a lower set has a homotopy
inverse when the comparison invariant holds at each stage. -/
theorem inverseLimit_of_stageComparison (h : ∀ j, d.StageComparison w j)
    {S : Set J} (hS : IsLowerSet S) :
    HasSimplicialHomotopyInverse (limMap (restrictMap (d.inverseTargetMap w) S)) :=
  hasSimplicialHomotopyInverse_limMap_of_inverseKanDiagrams_on_lowerSet (d.inverseTargetMap w) hS
    (fun j _ ↦ (h j).sourceKan) (fun j _ ↦ (h j).targetKan)
    (fun j _ ↦ (h j).sourceMatching) (fun j _ ↦ (h j).targetMatching) (fun j _ ↦ (h j).inverse)

/-- The actual limit comparison over any lower set of a well-order-continuous
one-cell enriched presentation has a simplicial homotopy inverse. -/
theorem wellOrderedInverseLimit [F.IsWellOrderContinuous] [IsIso (d.source.app ⊥)]
    (hbot : d.old ≫ p = d.source.app ⊥ ≫ d.lower.app ⊥)
    (hCell : ∀ j : J, ¬ IsMax j → IsWalkingArrowAttachment (F.map (homOfLE (Order.le_succ j))))
    (localData : LocalKanComparison w) {S : Set J} (hS : IsLowerSet S) :
    HasSimplicialHomotopyInverse (limMap (restrictMap (d.inverseTargetMap w) S)) :=
  d.inverseLimit_of_stageComparison w (d.wellOrderedComparison w hbot hCell localData) hS

omit [SuccOrder J] in
/-- At a supplied compatible enriched colimit, the original strict relative
target comparison has a simplicial homotopy inverse whenever the original
stage comparisons satisfy the inverse Kan invariant. -/
theorem globalComparison_of_stageComparison (h : ∀ j, d.StageComparison w j)
    {c : Cocone F} (hc : IsColimit c) {k : R ⟶ c.pt} {φ : c.pt → C}
    {b : RelativeBoundary k p φ} (q : d.CompatibleCocone c b) :
    HasSimplicialHomotopyInverse (strictTargetMap w b (targetBoundary w b) rfl rfl) := by
  let S : Set J := Set.univ
  let G := S.mono_coe.functor
  let dS := d.whisker G
  let cS := c.whisker G
  let qS := q.whisker d G
  let hEquiv : S ≃o J := OrderIso.Set.univ
  let hcS : IsColimit cS := hc.whiskerEquivalence hEquiv.equivalence
  let _ : Nonempty S := ⟨⟨⊥, Set.mem_univ _⟩⟩
  let e := dS.extensionLimitIso qS hcS
  let e' := (dS.targetDiagram w).extensionLimitIso (qS.target dS w) hcS
  let _ : (limit dS.inverseDiagram).KanComplex :=
    kanComplex_limit_of_matchingFibrations d.inverseDiagram isLowerSet_univ (fun j _ ↦ (h j).sourceMatching)
  let _ : (limit (dS.targetDiagram w).inverseDiagram).KanComplex :=
    kanComplex_limit_of_matchingFibrations (d.targetDiagram w).inverseDiagram isLowerSet_univ
      (fun j _ ↦ (h j).targetMatching)
  let _ : (strictExtensionSpace b).KanComplex := isFibrant_of_fibration e.hom
  let _ : (strictExtensionSpace (targetBoundary w b)).KanComplex := isFibrant_of_fibration e'.hom
  have hlim : HasSimplicialHomotopyInverse (limMap (dS.inverseTargetMap w)) :=
    d.inverseLimit_of_stageComparison w h (S := S) isLowerSet_univ
  exact inverse_of_comparisonIso (strictTargetMap w b (targetBoundary w b) rfl rfl)
    (limMap (dS.inverseTargetMap w)) e e' (dS.extensionLimitIso_target qS w hcS) hlim

/-- For an actual supplied compatible enriched colimit of the one-cell
well-order presentation, the original strict relative target comparison has
a simplicial homotopy inverse. This is the fixed-label transfinite comparison. -/
theorem wellOrderedGlobalComparison [F.IsWellOrderContinuous] [IsIso (d.source.app ⊥)]
    (hbot : d.old ≫ p = d.source.app ⊥ ≫ d.lower.app ⊥)
    (hCell : ∀ j : J, ¬ IsMax j → IsWalkingArrowAttachment (F.map (homOfLE (Order.le_succ j))))
    (localData : LocalKanComparison w) {c : Cocone F} (hc : IsColimit c) {k : R ⟶ c.pt} {φ : c.pt → C}
    {b : RelativeBoundary k p φ} (q : d.CompatibleCocone c b) :
    HasSimplicialHomotopyInverse (strictTargetMap w b (targetBoundary w b) rfl rfl) :=
  d.globalComparison_of_stageComparison w (d.wellOrderedComparison w hbot hCell localData) hc q

/-- A chosen powered strict extension on the compared side gives existence of
an actual powered strict extension on the original side. The family retains
its specified original object function and the two original strict triangles
by the strict extension representation. -/
theorem wellOrderedGlobal_existsFamily [F.IsWellOrderContinuous] [IsIso (d.source.app ⊥)]
    (hbot : d.old ≫ p = d.source.app ⊥ ≫ d.lower.app ⊥)
    (hCell : ∀ j : J, ¬ IsMax j → IsWalkingArrowAttachment (F.map (homOfLE (Order.le_succ j))))
    (localData : LocalKanComparison w) {c : Cocone F} (hc : IsColimit c) {k : R ⟶ c.pt} {φ : c.pt → C}
    {b : RelativeBoundary k p φ} (q : d.CompatibleCocone c b) {T : SSet.{u}}
    (z : StrictFamily (targetBoundary w b) T) : Nonempty (StrictFamily b T) := by
  obtain ⟨t, _, _⟩ := d.wellOrderedGlobalComparison w hbot hCell localData hc q
  exact ⟨strictExtensionEquiv b T ((strictExtensionEquiv (targetBoundary w b) T).symm z ≫ t)⟩

end RelativeBoundaryDiagram
end Induction
end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
