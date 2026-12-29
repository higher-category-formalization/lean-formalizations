module

public import LeanFormalizations.Quasicategories.WalkingCellProducts

/-!
# Strict relative comparison at simultaneous walking-arrow cells

The actual enriched-pushout pullback of strict extensions compares naturally
under a commuting target square. For a batch of walking-arrow cells its
coefficient maps are products of the original hom coefficient maps. The
supplied coproducts therefore suffice to give the original strict stage
fibration and the homotopy-invertible comparison of successive strict
extension spaces. This is the simultaneous-cell version of the successor
step of the corrected simplicial-enrichment proof of HTT A.3.2.24.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed EnrichedCategory SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

section Successor

variable {A B X Y R C D C' D' : SCat.{u}} {f : A ⟶ B} {g : A ⟶ X} {i : B ⟶ Y} {j : X ⟶ Y}
  {k : R ⟶ X} {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p') (h : IsPushout f g i j) {φ : Y → C}
  (b : RelativeBoundary (k ≫ j) p φ) (b' : RelativeBoundary (k ≫ j) p' (u₀.obj ∘ φ))
  (ho : b'.old = b.old ≫ u₀) (hl : b'.lower = b.lower ≫ v₀)

/-- The generic matching data on an old extension commute with the original
strict extension target change on both prescribed coordinates. -/
theorem enrichedMatchingData_target : enrichedMatchingData h b ≫ enrichedMatchingTargetMap f w (φ ∘ i.obj) =
    stageTargetMap w j b b' ho hl ≫ enrichedMatchingData h b' := by
  let a := enrichedMatchingData h b
  let a' := enrichedMatchingData h b'
  let m := enrichedMatchingTargetMap f w (φ ∘ i.obj)
  let t := stageTargetMap w j b b' ho hl
  let f₁' := pullback.fst (post ((u₀.obj ∘ φ) ∘ i.obj ∘ f.obj) p') (pre (p'.obj ∘ (u₀.obj ∘ φ) ∘ i.obj) f)
  let f₁ := pullback.fst (post ((φ ∘ i.obj) ∘ f.obj) p) (pre (p.obj ∘ (φ ∘ i.obj)) f)
  let f₂' := pullback.snd (post ((u₀.obj ∘ φ) ∘ i.obj ∘ f.obj) p') (pre (p'.obj ∘ (u₀.obj ∘ φ) ∘ i.obj) f)
  let f₂ := pullback.snd (post ((φ ∘ i.obj) ∘ f.obj) p) (pre (p.obj ∘ (φ ∘ i.obj)) f)
  apply pullback.hom_ext
  · let o := oldCoordinate h b
    let o' := oldCoordinate h b'
    let up := post ((φ ∘ i.obj) ∘ f.obj) u₀
    have hm : m ≫ f₁' = f₁ ≫ up := enrichedMatchingTargetMap_fst f w (φ ∘ i.obj)
    have ha : a ≫ f₁ = o := enrichedMatchingData_fst h b
    have ha' : a' ≫ f₁' = o' := enrichedMatchingData_fst h b'
    have ht : t ≫ o' = o ≫ up := oldCoordinate_target w h b b' ho hl
    change (a ≫ m) ≫ f₁' = (t ≫ a') ≫ f₁'
    calc
      _ = a ≫ (m ≫ f₁') := Category.assoc ..
      _ = a ≫ (f₁ ≫ up) := congrArg (a ≫ ·) hm
      _ = (a ≫ f₁) ≫ up := (Category.assoc ..).symm
      _ = o ≫ up := congrArg (· ≫ up) ha
      _ = t ≫ o' := ht.symm
      _ = t ≫ (a' ≫ f₁') := congrArg (t ≫ ·) ha'.symm
      _ = _ := (Category.assoc ..).symm
  · let o := lowerCoordinate (i := i) b
    let o' := lowerCoordinate (i := i) b'
    let up := postTransport v₀ (p.obj ∘ (φ ∘ i.obj)) (p'.obj ∘ ((u₀.obj ∘ φ) ∘ i.obj))
      (targetLabel_eq w (φ ∘ i.obj))
    have hm : m ≫ f₂' = f₂ ≫ up := enrichedMatchingTargetMap_snd f w (φ ∘ i.obj)
    have ha : a ≫ f₂ = o := enrichedMatchingData_snd h b
    have ha' : a' ≫ f₂' = o' := enrichedMatchingData_snd h b'
    have ht : t ≫ o' = o ≫ up := lowerCoordinate_target (i := i) w b b' ho hl
    change (a ≫ m) ≫ f₂' = (t ≫ a') ≫ f₂'
    calc
      _ = a ≫ (m ≫ f₂') := Category.assoc ..
      _ = a ≫ (f₂ ≫ up) := congrArg (a ≫ ·) hm
      _ = (a ≫ f₂) ≫ up := (Category.assoc ..).symm
      _ = o ≫ up := congrArg (· ≫ up) ha
      _ = t ≫ o' := ht.symm
      _ = t ≫ (a' ≫ f₂') := congrArg (t ≫ ·) ha'.symm
      _ = _ := (Category.assoc ..).symm

/-- The actual generic enriched-successor pullback isomorphism. -/
@[expose] def enrichedSuccessorIso (h : IsPushout f g i j) (b : RelativeBoundary (k ≫ j) p φ) :
    strictExtensionSpace b ≅ pullback (enrichedComparison f p (φ ∘ i.obj)) (enrichedMatchingData h b) :=
  (enrichedSuccessor_isPullback h b).isoPullback

@[reassoc (attr := simp)] theorem enrichedSuccessorIso_fst (h : IsPushout f g i j) (b : RelativeBoundary (k ≫ j) p φ) :
    (enrichedSuccessorIso h b).hom ≫ pullback.fst _ _ = newCoordinate (i := i) b :=
  (enrichedSuccessor_isPullback h b).isoPullback_hom_fst

@[reassoc (attr := simp)] theorem enrichedSuccessorIso_snd (h : IsPushout f g i j) (b : RelativeBoundary (k ≫ j) p φ) :
    (enrichedSuccessorIso h b).hom ≫ pullback.snd _ _ = stageRestriction j b :=
  (enrichedSuccessor_isPullback h b).isoPullback_hom_snd

/-- The actual pullback map on the original generic successor data, given the
new-piece and old-stage target changes. -/
@[expose] def enrichedSuccessorMap :
    pullback (enrichedComparison f p (φ ∘ i.obj)) (enrichedMatchingData h b) ⟶
      pullback (enrichedComparison f p' ((u₀.obj ∘ φ) ∘ i.obj)) (enrichedMatchingData h b') :=
  pullback.map _ _ _ _ (post (φ ∘ i.obj) u₀) (stageTargetMap w j b b' ho hl)
    (enrichedMatchingTargetMap f w (φ ∘ i.obj)) (enrichedComparison_target f w (φ ∘ i.obj))
    (enrichedMatchingData_target w h b b' ho hl)

@[reassoc (attr := simp)] theorem enrichedSuccessorMap_fst :
    enrichedSuccessorMap w h b b' ho hl ≫ pullback.fst _ _ = pullback.fst _ _ ≫ post (φ ∘ i.obj) u₀ :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] theorem enrichedSuccessorMap_snd :
    enrichedSuccessorMap w h b b' ho hl ≫ pullback.snd _ _ = pullback.snd _ _ ≫ stageTargetMap w j b b' ho hl :=
  pullback.lift_snd ..

/-- Under the original generic successor isomorphisms, postcomposition of
strict extensions is the actual pullback comparison. -/
theorem enrichedSuccessorIso_target : strictTargetMap w b b' ho hl ≫ (enrichedSuccessorIso h b').hom =
    (enrichedSuccessorIso h b).hom ≫ enrichedSuccessorMap w h b b' ho hl := by
  apply pullback.hom_ext
  · simp only [Category.assoc, enrichedSuccessorIso_fst, enrichedSuccessorMap_fst, enrichedSuccessorIso_fst_assoc]
    exact newCoordinate_target (i := i) w b b' ho hl
  · simp only [Category.assoc, enrichedSuccessorIso_snd, enrichedSuccessorMap_snd, enrichedSuccessorIso_snd_assoc]
    exact stageRestriction_targetMap w j b b' ho hl

/-- The original strict stage restriction is fibrational whenever the actual
matching comparison of the new piece is fibrational. -/
theorem enrichedStage_fibration (h : IsPushout f g i j) (b : RelativeBoundary (k ≫ j) p φ)
    [Fibration (enrichedComparison f p (φ ∘ i.obj))] : Fibration (stageRestriction j b) := by
  let _ := kanFibration_pullback_snd (enrichedComparison f p (φ ∘ i.obj)) (enrichedMatchingData h b)
  rw [← enrichedSuccessorIso_snd h b]
  infer_instance

include h in
/-- The original strict target comparison at any supplied enriched pushout
has a homotopy inverse when the actual matching cospans are Kan, their
matching comparisons are fibrational, and the three original maps changing
targets have homotopy inverses. -/
theorem enrichedStageTarget_inverse
    [(space (φ ∘ i.obj)).KanComplex] [(space (u₀.obj ∘ (φ ∘ i.obj))).KanComplex]
    [(enrichedMatching f p (φ ∘ i.obj)).KanComplex]
    [(enrichedMatching f p' (u₀.obj ∘ (φ ∘ i.obj))).KanComplex]
    [Fibration (enrichedComparison f p (φ ∘ i.obj))]
    [Fibration (enrichedComparison f p' (u₀.obj ∘ (φ ∘ i.obj)))]
    [(strictExtensionSpace (shrinkBoundary j b)).KanComplex]
    [(strictExtensionSpace (shrinkBoundary j b')).KanComplex]
    (hOld : HasSimplicialHomotopyInverse (stageTargetMap w j b b' ho hl))
    (hNew : HasSimplicialHomotopyInverse (post (φ ∘ i.obj) u₀))
    (hMatching : HasSimplicialHomotopyInverse (enrichedMatchingTargetMap f w (φ ∘ i.obj))) :
    HasSimplicialHomotopyInverse (strictTargetMap w b b' ho hl) := by
  let q := enrichedComparison f p (φ ∘ i.obj)
  let q' := enrichedComparison f p' (u₀.obj ∘ (φ ∘ i.obj))
  let _ : Fibration (enrichedComparison f p' ((u₀.obj ∘ φ) ∘ i.obj)) := inferInstanceAs (Fibration q')
  let a := enrichedMatchingData h b
  let a' := enrichedMatchingData h b'
  let t := stageTargetMap w j b b' ho hl
  let up := post (φ ∘ i.obj) u₀
  let m := enrichedMatchingTargetMap f w (φ ∘ i.obj)
  let changeMap := enrichedSuccessorMap w h b b' ho hl
  let orig := strictTargetMap w b b' ho hl
  let e := enrichedSuccessorIso h b
  let e' := enrichedSuccessorIso h b'
  have hCompInv : HasSimplicialHomotopyInverse changeMap :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans t up m
      (enrichedMatchingData_target w h b b' ho hl).symm (enrichedComparison_target f w (φ ∘ i.obj)).symm
      hOld hNew hMatching
  let _ : Fibration (stageRestriction j b) := enrichedStage_fibration h b
  let _ : Fibration (stageRestriction j b') := enrichedStage_fibration h b'
  let _ : (strictExtensionSpace b).KanComplex := isFibrant_of_fibration (stageRestriction j b)
  let _ : (strictExtensionSpace b').KanComplex := isFibrant_of_fibration (stageRestriction j b')
  let _ : Fibration (pullback.snd q a) := kanFibration_pullback_snd q a
  let _ : Fibration (pullback.snd q' a') := kanFibration_pullback_snd q' a'
  let _ : (pullback q a).KanComplex := isFibrant_of_fibration (pullback.snd q a)
  let _ : (pullback q' a').KanComplex := isFibrant_of_fibration (pullback.snd q' a')
  let _ : (pullback (enrichedComparison f p' ((u₀.obj ∘ φ) ∘ i.obj)) (enrichedMatchingData h b')).KanComplex :=
    inferInstanceAs ((pullback q' a').KanComplex)
  have he : orig ≫ e'.hom = e.hom ≫ changeMap := enrichedSuccessorIso_target w h b b' ho hl
  have he' : changeMap ≫ e'.inv = e.inv ≫ orig := by
    apply (cancel_epi e.hom).1
    calc
      _ = (e.hom ≫ changeMap) ≫ e'.inv := (Category.assoc ..).symm
      _ = (orig ≫ e'.hom) ≫ e'.inv := congrArg (· ≫ e'.inv) he.symm
      _ = orig := by rw [Category.assoc, e'.hom_inv_id, Category.comp_id]
      _ = (𝟙 _) ≫ orig := (Category.id_comp _).symm
      _ = (e.hom ≫ e.inv) ≫ orig := congrArg (· ≫ orig) e.hom_inv_id.symm
      _ = _ := Category.assoc ..
  exact hasSimplicialHomotopyInverse_of_iso_square changeMap orig e.inv e'.inv he' hCompInv

end Successor

section Batch

variable {α : Type v} {K L : α → SSet.{u}} {r : ∀ a, K a ⟶ L a} {X Y R C D : SCat.{u}}
  {f : X ⟶ Y} (c : AttachCells.{w} (fun a ↦ walkingSimplicialArrow.map (r a)) f)
  {k : R ⟶ X} {p : C ⟶ D} {φ : Y → C} (b : RelativeBoundary (k ≫ f) p φ)
  (hm : ∀ a, Mono (r a))

include c hm in
/-- The original strict restriction through a supplied simultaneous walking
attachment is a Kan fibration, using only its actual coproducts and pushout. -/
theorem walkingBatchStage_fibration (hp : ∀ x y : C, Fibration (p.map x y)) : Fibration (stageRestriction f b) := by
  let _ : Fibration (enrichedComparison c.m p (φ ∘ c.g₂.obj)) :=
    walkingComparison_fibration c (φ ∘ c.g₂.obj) p hm hp
  exact enrichedStage_fibration c.isPushout.flip b

include c hm in
/-- A Kan old extension space gives a Kan new extension space for any supplied
simultaneous walking attachment. -/
theorem walkingBatchStage_kan [(strictExtensionSpace (shrinkBoundary f b)).KanComplex]
    (hp : ∀ x y : C, Fibration (p.map x y)) : (strictExtensionSpace b).KanComplex := by
  let _ := walkingBatchStage_fibration c b hm hp
  exact isFibrant_of_fibration (stageRestriction f b)

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')
  (b' : RelativeBoundary (k ≫ f) p' (u₀.obj ∘ φ)) (ho : b'.old = b.old ≫ u₀) (hl : b'.lower = b.lower ≫ v₀)

include c hm in
/-- The original strict target comparison through a simultaneous walking-arrow
attachment is homotopy invertible under the original local coefficient Kan
hypotheses and a homotopy inverse on the old extension comparison. No
unrestricted enriched colimit existence or comparing-map fibration is needed. -/
theorem walkingBatchTarget_inverse (localData : RelativeBoundaryDiagram.LocalKanComparison w)
    [(strictExtensionSpace (shrinkBoundary f b)).KanComplex]
    [(strictExtensionSpace (shrinkBoundary f b')).KanComplex]
    (hOld : HasSimplicialHomotopyInverse (stageTargetMap w f b b' ho hl)) :
    HasSimplicialHomotopyInverse (strictTargetMap w b b' ho hl) := by
  let labels := φ ∘ c.g₂.obj
  let labels' := u₀.obj ∘ labels
  let _ : (space labels).KanComplex := walkingNew_kan c labels localData.sourceKan
  let _ : (space labels').KanComplex := walkingNew_kan c labels' localData.targetKan
  let _ : (enrichedMatching c.m p labels).KanComplex := walkingMatching_kan c labels p hm localData.sourceKan localData.lowerKan
  let _ : (enrichedMatching c.m p' labels').KanComplex := walkingMatching_kan c labels' p' hm localData.targetKan localData.lowerTargetKan
  let _ : Fibration (enrichedComparison c.m p labels) := walkingComparison_fibration c labels p hm localData.sourceFibration
  let _ : Fibration (enrichedComparison c.m p' labels') := walkingComparison_fibration c labels' p' hm localData.targetFibration
  exact enrichedStageTarget_inverse w c.isPushout.flip b b' ho hl hOld
    (walkingNewTarget_inverse c labels localData.upperInverse) (walkingMatchingTarget_inverse c labels w localData)

end Batch

section CompatibleBatch

variable {α : Type v} {K L : α → SSet.{u}} {r : ∀ a, K a ⟶ L a} {X Y R C D : SCat.{u}}
  {f : X ⟶ Y} (c : AttachCells.{w} (fun a ↦ walkingSimplicialArrow.map (r a)) f)
  {kX : R ⟶ X} {kY : R ⟶ Y} {p : C ⟶ D} {φX : X → C} {φY : Y → C}
  (bX : RelativeBoundary kX p φX) (bY : RelativeBoundary kY p φY)
  (hφ : φY ∘ f.obj = φX) (hk : kX ≫ f = kY) (ho : bX.old = bY.old) (hl : bX.lower = f ≫ bY.lower)
  (hm : ∀ a, Mono (r a))

include c hm in
/-- The original restriction of supplied compatible boundary data across a
simultaneous walking-arrow attachment is fibrational. -/
theorem strictSourceMap_batch_fibration (hp : ∀ x y : C, Fibration (p.map x y)) :
    Fibration (strictSourceMap f bX bY hφ hk ho hl) := by
  subst φX
  subst kY
  have h := relativeBoundary_ext ho hl (b' := shrinkBoundary f bY)
  subst bX
  rw [strictSourceMap_stage]
  exact walkingBatchStage_fibration c bY hm hp

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')
  (bX' : RelativeBoundary kX p' (u₀.obj ∘ φX)) (bY' : RelativeBoundary kY p' (u₀.obj ∘ φY))
  (hoX : bX'.old = bX.old ≫ u₀) (hlX : bX'.lower = bX.lower ≫ v₀)
  (hoY : bY'.old = bY.old ≫ u₀) (hlY : bY'.lower = bY.lower ≫ v₀)

include c hm hφ hk ho hl in
/-- The original target comparison for a supplied simultaneous walking-arrow
attachment with compatible stage boundaries has a homotopy inverse under
the local Kan comparison data and the original old comparison inverse. -/
theorem strictSourceMap_batch_inverse (localData : RelativeBoundaryDiagram.LocalKanComparison w)
    [hKanX : (strictExtensionSpace bX).KanComplex] [hKanX' : (strictExtensionSpace bX').KanComplex]
    (hOld : HasSimplicialHomotopyInverse (strictTargetMap w bX bX' hoX hlX)) :
    HasSimplicialHomotopyInverse (strictTargetMap w bY bY' hoY hlY) := by
  subst φX
  subst kY
  have h : bX = shrinkBoundary f bY := relativeBoundary_ext ho hl
  subst bX
  have h' : bX' = shrinkBoundary f bY' := relativeBoundary_ext (hoX.trans hoY.symm) (by
    change bX'.lower = f ≫ bY'.lower
    rw [hlX, hlY, hl, Category.assoc])
  have hKanX'' : (strictExtensionSpace (shrinkBoundary f bY')).KanComplex := h' ▸ hKanX'
  subst bX'
  let _ := hKanX''
  exact walkingBatchTarget_inverse c bY hm w bY' hoY hlY localData hOld

end CompatibleBatch
end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
