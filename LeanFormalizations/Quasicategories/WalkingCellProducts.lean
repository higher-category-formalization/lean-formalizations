module

public import LeanFormalizations.Quasicategories.FixedFamilyCoproducts
public import LeanFormalizations.Quasicategories.StrictCellInduction
public import LeanFormalizations.Quasicategories.KanProductComparison

/-!
# Matching products for simultaneous enriched attachments

The two actual coproduct cofans of an enriched `AttachCells` stage give
product fans of fixed-object mapping spaces. The matching pullback for the
aggregate coproduct map is the product of the individual matching
pullbacks. All projections restrict along the original coproduct legs;
the equation for the coproduct map identifies the labels on their shared
sources. For walking-arrow cells these are the usual hom cotensors and
Leibniz cotensor matching objects. This handles the simultaneous successor
stage of the corrected strict-relative argument for HTT A.3.2.24.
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

section MatchingProducts

variable {α : Type v} {A B : α → SCat.{u}} {g : ∀ a, A a ⟶ B a} {X Y C D : SCat.{u}}
  {f : X ⟶ Y} (c : AttachCells.{w} g f) (φ : c.cofan₂.pt → C) (p : C ⟶ D)

/-- The specified labels on an original new cell. -/
abbrev cellLabels (a : c.ι) : B (c.π a) → C := φ ∘ (c.cofan₂.inj a).obj

/-- The labels on an original attaching source. -/
abbrev attachingLabels (a : c.ι) : A (c.π a) → C := cellLabels c φ a ∘ (g (c.π a)).obj

/-- The actual coproduct map identifies the two prescribed attaching labels. -/
theorem attachingLabels_eq (a : c.ι) : (φ ∘ c.m.obj) ∘ (c.cofan₁.inj a).obj = attachingLabels c φ a :=
  congrArg (fun q : A (c.π a) ⟶ c.cofan₂.pt ↦ φ ∘ q.obj) (c.hm a)

/-- Restriction to a new cell along its original coproduct injection. -/
abbrev newCellProjection (a : c.ι) : space φ ⟶ space (cellLabels c φ a) := pre φ (c.cofan₂.inj a)

/-- Restriction to an attaching source along its original coproduct injection,
with the original coproduct equation identifying the labels. -/
abbrev oldCellProjection (a : c.ι) : space (φ ∘ c.m.obj) ⟶ space (attachingLabels c φ a) :=
  restriction (c.cofan₁.inj a) (φ ∘ c.m.obj) (attachingLabels c φ a) (attachingLabels_eq c φ a)

/-- The aggregate restriction on a cell is the original individual restriction
from the family on that cell. -/
theorem coproductRestriction_cell (a : c.ι) :
    pre φ c.m ≫ oldCellProjection c φ a = newCellProjection c φ a ≫ pre (cellLabels c φ a) (g (c.π a)) := by
  have h₁ := restriction_comp (c.cofan₁.inj a) c.m (φ := φ) (ψ := φ ∘ c.m.obj) (χ := attachingLabels c φ a)
    rfl (attachingLabels_eq c φ a)
  have h₂ := restriction_comp (g (c.π a)) (c.cofan₂.inj a) (φ := φ) (ψ := cellLabels c φ a)
    (χ := attachingLabels c φ a) rfl rfl
  rw [restriction_rfl] at h₁
  rw [restriction_rfl, restriction_rfl] at h₂
  exact h₁.trans ((restriction_congr (c.hm a) _ _).trans h₂.symm)

/-- Target postcomposition commutes with the transported old-cell restriction. -/
theorem oldCellProjection_post (a : c.ι) :
    oldCellProjection c φ a ≫ post (attachingLabels c φ a) p =
      post (φ ∘ c.m.obj) p ≫ oldCellProjection c (p.obj ∘ φ) a :=
  restriction_post (c.cofan₁.inj a) p (attachingLabels_eq c φ a)

/-- The actual new-piece fixed-object space is the product of the spaces of
families on the original new cells. -/
abbrev newCellFan : Fan (fun a : c.ι ↦ space (cellLabels c φ a)) :=
  Fan.mk (space φ) (newCellProjection c φ)

/-- The actual old-piece fixed-object space is a product, with the transported
attaching labels on each original cell. -/
abbrev oldCellFan : Fan (fun a : c.ι ↦ space (attachingLabels c φ a)) :=
  Fan.mk (space (φ ∘ c.m.obj)) (oldCellProjection c φ)

/-- The old coproduct fan is a limit with its original source restrictions. -/
def oldCellFanIsLimit : IsLimit (oldCellFan c φ) :=
  cofanMappingFanIsLimit c.cofan₁ (φ ∘ c.m.obj) (attachingLabels c φ) (attachingLabels_eq c φ) c.isColimit₁

/-- The new coproduct fan is a limit with its original source restrictions. -/
def newCellFanIsLimit : IsLimit (newCellFan c φ) := by
  let m := cofanMappingFan c.cofan₂ φ (cellLabels c φ) (fun _ ↦ rfl)
  have hm := cofanMappingFanIsLimit c.cofan₂ φ (cellLabels c φ) (fun _ ↦ rfl) c.isColimit₂
  apply hm.ofIsoLimit
  refine Fan.ext (Iso.refl _) (fun a ↦ ?_)
  rw [Iso.refl_hom, Category.id_comp]
  exact cofanMappingFan_proj_pre c.cofan₂ φ a

/-- Restrict an actual aggregate matching pair to the two original matching
coordinates on one cell. -/
@[expose] def matchingCellProjection (a : c.ι) : enrichedMatching c.m p φ ⟶
    enrichedMatching (g (c.π a)) p (cellLabels c φ a) :=
  pullback.lift (pullback.fst _ _ ≫ oldCellProjection c φ a)
    (pullback.snd _ _ ≫ newCellProjection c (p.obj ∘ φ) a) (by
      rw [Category.assoc, oldCellProjection_post, ← Category.assoc, pullback.condition, Category.assoc,
        coproductRestriction_cell, Category.assoc]
      rfl)

@[reassoc (attr := simp)] theorem matchingCellProjection_fst (a : c.ι) :
    matchingCellProjection c φ p a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ oldCellProjection c φ a :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] theorem matchingCellProjection_snd (a : c.ι) :
    matchingCellProjection c φ p a ≫ pullback.snd _ _ = pullback.snd _ _ ≫ newCellProjection c (p.obj ∘ φ) a :=
  pullback.lift_snd ..

/-- The aggregate comparison has the individual comparisons as its original
cell projections. -/
theorem matchingCellProjection_comparison (a : c.ι) :
    enrichedComparison c.m p φ ≫ matchingCellProjection c φ p a =
      newCellProjection c φ a ≫ enrichedComparison (g (c.π a)) p (cellLabels c φ a) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, matchingCellProjection_fst, enrichedComparison_fst, enrichedComparison_fst_assoc]
    exact coproductRestriction_cell c φ a
  · simp only [Category.assoc, matchingCellProjection_snd, enrichedComparison_snd, enrichedComparison_snd_assoc]
    exact (pre_post (c.cofan₂.inj a) p φ).symm

/-- The actual matching object of the aggregate coproduct map is the product
of the individual matching objects. -/
abbrev matchingCellFan : Fan (fun a : c.ι ↦ enrichedMatching (g (c.π a)) p (cellLabels c φ a)) :=
  Fan.mk (enrichedMatching c.m p φ) (matchingCellProjection c φ p)

/-- The given coproduct cofans suffice to exhibit the matching object as the
product of the original matching pairs, including the empty family. -/
def matchingCellFanIsLimit : IsLimit (matchingCellFan c φ p) := by
  let hOld := oldCellFanIsLimit c φ
  let hLower := newCellFanIsLimit c (p.obj ∘ φ)
  let hOldLower := oldCellFanIsLimit c (p.obj ∘ φ)
  let old (s : Fan (fun a : c.ι ↦ enrichedMatching (g (c.π a)) p (cellLabels c φ a))) :=
    Fan.IsLimit.lift hOld (fun a ↦ s.proj a ≫ pullback.fst _ _)
  let lower (s : Fan (fun a : c.ι ↦ enrichedMatching (g (c.π a)) p (cellLabels c φ a))) :=
    Fan.IsLimit.lift hLower (fun a ↦ s.proj a ≫ pullback.snd _ _)
  have old_fac (s : Fan (fun a : c.ι ↦ enrichedMatching (g (c.π a)) p (cellLabels c φ a))) (a : c.ι) :
      old s ≫ oldCellProjection c φ a = s.proj a ≫ pullback.fst _ _ := Fan.IsLimit.fac hOld _ a
  have lower_fac (s : Fan (fun a : c.ι ↦ enrichedMatching (g (c.π a)) p (cellLabels c φ a))) (a : c.ι) :
      lower s ≫ newCellProjection c (p.obj ∘ φ) a = s.proj a ≫ pullback.snd _ _ := Fan.IsLimit.fac hLower _ a
  let glued (s : Fan (fun a : c.ι ↦ enrichedMatching (g (c.π a)) p (cellLabels c φ a))) :
      s.pt ⟶ enrichedMatching c.m p φ := pullback.lift (old s) (lower s) (by
    apply Fan.IsLimit.hom_ext hOldLower
    intro a
    change (old s ≫ post (φ ∘ c.m.obj) p) ≫ oldCellProjection c (p.obj ∘ φ) a =
      (lower s ≫ pre (p.obj ∘ φ) c.m) ≫ oldCellProjection c (p.obj ∘ φ) a
    rw [Category.assoc, ← oldCellProjection_post, ← Category.assoc, old_fac,
      Category.assoc, pullback.condition, Category.assoc (lower s), coproductRestriction_cell,
      ← Category.assoc (lower s), lower_fac, Category.assoc]
    rfl)
  refine Fan.IsLimit.mk _ glued ?_ ?_
  · intro s a
    apply pullback.hom_ext
    · change (glued s ≫ matchingCellProjection c φ p a) ≫ _ = _
      rw [Category.assoc, matchingCellProjection_fst, ← Category.assoc]
      dsimp only [glued]
      rw [pullback.lift_fst, old_fac]
    · change (glued s ≫ matchingCellProjection c φ p a) ≫ _ = _
      rw [Category.assoc, matchingCellProjection_snd, ← Category.assoc]
      dsimp only [glued]
      rw [pullback.lift_snd, lower_fac]
  · intro s m hm
    apply pullback.hom_ext
    · dsimp only [glued]
      rw [pullback.lift_fst]
      apply Fan.IsLimit.hom_ext hOld
      intro a
      change (m ≫ pullback.fst _ _) ≫ oldCellProjection c φ a = old s ≫ oldCellProjection c φ a
      rw [old_fac, Category.assoc, ← matchingCellProjection_fst, ← Category.assoc]
      exact congrArg (· ≫ pullback.fst _ _) (hm a)
    · dsimp only [glued]
      rw [pullback.lift_snd]
      apply Fan.IsLimit.hom_ext hLower
      intro a
      change (m ≫ pullback.snd _ _) ≫ newCellProjection c (p.obj ∘ φ) a = lower s ≫ newCellProjection c (p.obj ∘ φ) a
      rw [lower_fac, Category.assoc, ← matchingCellProjection_snd, ← Category.assoc]
      exact congrArg (· ≫ pullback.snd _ _) (hm a)

end MatchingProducts


section TargetMatching

variable {A B C D C' D' : SCat.{u}} {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}

/-- Source restriction commutes with transported postcomposition, including
identifications of the prescribed labels on both source and target. -/
theorem restriction_postTransport (f : A ⟶ B) (a : C ⟶ D) {φ : B → C} {ψ : A → C}
    (h : φ ∘ f.obj = ψ) {φ' : B → D} {ψ' : A → D}
    (hφ : a.obj ∘ φ = φ') (hψ : a.obj ∘ ψ = ψ') (h' : φ' ∘ f.obj = ψ') :
    restriction f φ ψ h ≫ postTransport a ψ ψ' hψ =
      postTransport a φ φ' hφ ≫ restriction f φ' ψ' h' := by
  subst φ'
  subst ψ'
  rw [postTransport_rfl, postTransport_rfl]
  exact restriction_post f a h

/-- The literal-label case of source restriction and transported postcomposition. -/
theorem pre_postTransport (f : A ⟶ B) (a : C ⟶ D) {φ : B → C} {φ' : B → D}
    (h : a.obj ∘ φ = φ') :
    pre φ f ≫ postTransport a (φ ∘ f.obj) (φ' ∘ f.obj) (congrArg (· ∘ f.obj) h) =
      postTransport a φ φ' h ≫ pre φ' f := by
  rw [← restriction_rfl f φ, ← restriction_rfl f φ']
  exact restriction_postTransport f a rfl h (congrArg (· ∘ f.obj) h) rfl

variable (f : A ⟶ B) (w : CommSq p u₀ v₀ p') (φ : B → C)

/-- The actual comparison of generic matching objects under a commuting target
square. The lower coordinate uses the equality of labels supplied by the square. -/
@[expose] def enrichedMatchingTargetMap : enrichedMatching f p φ ⟶ enrichedMatching f p' (u₀.obj ∘ φ) :=
  pullback.lift (pullback.fst _ _ ≫ post (φ ∘ f.obj) u₀)
    (pullback.snd _ _ ≫ postTransport v₀ (p.obj ∘ φ) (p'.obj ∘ (u₀.obj ∘ φ)) (targetLabel_eq w φ)) (by
      let a := pullback.fst (post (φ ∘ f.obj) p) (pre (p.obj ∘ φ) f)
      let b := pullback.snd (post (φ ∘ f.obj) p) (pre (p.obj ∘ φ) f)
      let onSource := post (φ ∘ f.obj) u₀
      let oldLower := post (φ ∘ f.obj) p
      let newLower := post ((u₀.obj ∘ φ) ∘ f.obj) p'
      let onShared := postTransport v₀ (p.obj ∘ (φ ∘ f.obj)) (p'.obj ∘ (u₀.obj ∘ (φ ∘ f.obj)))
        (targetLabel_eq w (φ ∘ f.obj))
      let onLower := postTransport v₀ (p.obj ∘ φ) (p'.obj ∘ (u₀.obj ∘ φ)) (targetLabel_eq w φ)
      let oldPre := pre (p.obj ∘ φ) f
      let newPre := pre (p'.obj ∘ (u₀.obj ∘ φ)) f
      change (a ≫ onSource) ≫ newLower = (b ≫ onLower) ≫ newPre
      calc
        _ = a ≫ (onSource ≫ newLower) := Category.assoc ..
        _ = a ≫ (oldLower ≫ onShared) := congrArg (a ≫ ·) (postTarget_square w (φ ∘ f.obj))
        _ = (a ≫ oldLower) ≫ onShared := (Category.assoc ..).symm
        _ = (b ≫ oldPre) ≫ onShared := congrArg (· ≫ onShared) (pullback.condition (f := oldLower) (g := oldPre))
        _ = b ≫ (oldPre ≫ onShared) := Category.assoc ..
        _ = b ≫ (onLower ≫ newPre) := congrArg (b ≫ ·) (pre_postTransport f v₀ (targetLabel_eq w φ))
        _ = _ := (Category.assoc ..).symm)

@[reassoc (attr := simp)] theorem enrichedMatchingTargetMap_fst :
    enrichedMatchingTargetMap f w φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ post (φ ∘ f.obj) u₀ :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] theorem enrichedMatchingTargetMap_snd :
    enrichedMatchingTargetMap f w φ ≫ pullback.snd _ _ = pullback.snd _ _ ≫
      postTransport v₀ (p.obj ∘ φ) (p'.obj ∘ (u₀.obj ∘ φ)) (targetLabel_eq w φ) := pullback.lift_snd ..

/-- The actual generic comparison map commutes with target comparison. -/
theorem enrichedComparison_target : enrichedComparison f p φ ≫ enrichedMatchingTargetMap f w φ =
    post φ u₀ ≫ enrichedComparison f p' (u₀.obj ∘ φ) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, enrichedMatchingTargetMap_fst, enrichedComparison_fst_assoc, enrichedComparison_fst]
    exact pre_post f u₀ φ
  · simp only [Category.assoc, enrichedMatchingTargetMap_snd, enrichedComparison_snd_assoc, enrichedComparison_snd]
    exact (postTarget_square w φ).symm

/-- The generic matching target comparison is identified by forward evaluation
with the original Kan coefficient-space matching comparison. -/
theorem walkingMatchingIso_target {K L : SSet.{u}} (r : K ⟶ L) (labels : asSCat L → C) :
    enrichedMatchingTargetMap (walkingSimplicialArrow.map r) w labels ≫ (walkingMatchingIso r p' (u₀.obj ∘ labels)).hom =
      (walkingMatchingIso r p labels).hom ≫ KanGeneratorSquare.vertical r
        (targetHomSquare w (labels .source) (labels .target)) := by
  let g := walkingSimplicialArrow.map r
  let labels' := u₀.obj ∘ labels
  let sq := targetHomSquare w (labels .source) (labels .target)
  let m := enrichedMatchingTargetMap g w labels
  let v := KanGeneratorSquare.vertical r sq
  let e := walkingMatchingIso r p labels
  let e' := walkingMatchingIso r p' labels'
  let a := pullback.fst (post (labels ∘ g.obj) p) (pre (p.obj ∘ labels) g)
  let a' := pullback.fst (post (labels' ∘ g.obj) p') (pre (p'.obj ∘ labels') g)
  let b := pullback.snd (post (labels ∘ g.obj) p) (pre (p.obj ∘ labels) g)
  let b' := pullback.snd (post (labels' ∘ g.obj) p') (pre (p'.obj ∘ labels') g)
  let f₁ := pullback.fst ((ihom K).map (cellHomMap p labels)) ((MonoidalClosed.pre r).app _)
  let f₁' := pullback.fst ((ihom K).map (cellHomMap p' labels')) ((MonoidalClosed.pre r).app _)
  let f₂ := pullback.snd ((ihom K).map (cellHomMap p labels)) ((MonoidalClosed.pre r).app _)
  let f₂' := pullback.snd ((ihom K).map (cellHomMap p' labels')) ((MonoidalClosed.pre r).app _)
  apply pullback.hom_ext
  · let x := walkingArrowIso (D := C) (labels ∘ g.obj)
    let x' := walkingArrowIso (D := C') (labels' ∘ g.obj)
    let up := (ihom K).map (u₀.map (labels .source) (labels .target))
    let po := post (labels ∘ g.obj) u₀
    have hm : m ≫ a' = a ≫ po := enrichedMatchingTargetMap_fst g w labels
    have he : e.hom ≫ f₁ = a ≫ x.hom := walkingMatchingIso_fst r p labels
    have he' : e'.hom ≫ f₁' = a' ≫ x'.hom := walkingMatchingIso_fst r p' labels'
    have hv : v ≫ f₁' = f₁ ≫ up := KanGeneratorSquare.vertical_fst r sq
    have hx : po ≫ x'.hom = x.hom ≫ up := walkingArrowIso_post (labels ∘ g.obj) u₀
    change (m ≫ e'.hom) ≫ f₁' = (e.hom ≫ v) ≫ f₁'
    calc
      _ = m ≫ (e'.hom ≫ f₁') := Category.assoc ..
      _ = m ≫ (a' ≫ x'.hom) := congrArg (m ≫ ·) he'
      _ = (m ≫ a') ≫ x'.hom := (Category.assoc ..).symm
      _ = (a ≫ po) ≫ x'.hom := congrArg (· ≫ x'.hom) hm
      _ = a ≫ (po ≫ x'.hom) := Category.assoc ..
      _ = a ≫ (x.hom ≫ up) := congrArg (a ≫ ·) hx
      _ = (a ≫ x.hom) ≫ up := (Category.assoc ..).symm
      _ = (e.hom ≫ f₁) ≫ up := congrArg (· ≫ up) he.symm
      _ = e.hom ≫ (f₁ ≫ up) := Category.assoc ..
      _ = e.hom ≫ (v ≫ f₁') := congrArg (e.hom ≫ ·) hv.symm
      _ = _ := (Category.assoc ..).symm
  · let x := walkingArrowIso (D := D) (p.obj ∘ labels)
    let x' := walkingArrowIso (D := D') (p'.obj ∘ labels')
    let up := (ihom L).map (targetHomMap w (labels .source) (labels .target))
    let po := postTransport v₀ (p.obj ∘ labels) (p'.obj ∘ labels') (targetLabel_eq w labels)
    have hm : m ≫ b' = b ≫ po := enrichedMatchingTargetMap_snd g w labels
    have he : e.hom ≫ f₂ = b ≫ x.hom := walkingMatchingIso_snd r p labels
    have he' : e'.hom ≫ f₂' = b' ≫ x'.hom := walkingMatchingIso_snd r p' labels'
    have hv : v ≫ f₂' = f₂ ≫ up := KanGeneratorSquare.vertical_snd r sq
    have hx : po ≫ x'.hom = x.hom ≫ up := walkingArrowIso_postTransport v₀ (targetLabel_eq w labels)
    change (m ≫ e'.hom) ≫ f₂' = (e.hom ≫ v) ≫ f₂'
    calc
      _ = m ≫ (e'.hom ≫ f₂') := Category.assoc ..
      _ = m ≫ (b' ≫ x'.hom) := congrArg (m ≫ ·) he'
      _ = (m ≫ b') ≫ x'.hom := (Category.assoc ..).symm
      _ = (b ≫ po) ≫ x'.hom := congrArg (· ≫ x'.hom) hm
      _ = b ≫ (po ≫ x'.hom) := Category.assoc ..
      _ = b ≫ (x.hom ≫ up) := congrArg (b ≫ ·) hx
      _ = (b ≫ x.hom) ≫ up := (Category.assoc ..).symm
      _ = (e.hom ≫ f₂) ≫ up := congrArg (· ≫ up) he.symm
      _ = e.hom ≫ (f₂ ≫ up) := Category.assoc ..
      _ = e.hom ≫ (v ≫ f₂') := congrArg (e.hom ≫ ·) hv.symm
      _ = _ := (Category.assoc ..).symm

end TargetMatching

section CellMaps

variable {α : Type v} {A B : α → SCat.{u}} {g : ∀ a, A a ⟶ B a} {X Y C D C' D' : SCat.{u}}
  {f : X ⟶ Y} (c : AttachCells.{w} g f) (φ : c.cofan₂.pt → C)
  {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')

/-- The actual aggregate target change commutes with the original matching
projection on every cell. -/
theorem matchingCellProjection_target (a : c.ι) :
    enrichedMatchingTargetMap c.m w φ ≫ matchingCellProjection c (u₀.obj ∘ φ) p' a =
      matchingCellProjection c φ p a ≫ enrichedMatchingTargetMap (g (c.π a)) w (cellLabels c φ a) := by
  let z := matchingCellProjection c φ p a
  let z' := matchingCellProjection c (u₀.obj ∘ φ) p' a
  let m := enrichedMatchingTargetMap c.m w φ
  let m' := enrichedMatchingTargetMap (g (c.π a)) w (cellLabels c φ a)
  let fo := pullback.fst (post (φ ∘ c.m.obj) p) (pre (p.obj ∘ φ) c.m)
  let fo' := pullback.fst (post ((u₀.obj ∘ φ) ∘ c.m.obj) p') (pre (p'.obj ∘ (u₀.obj ∘ φ)) c.m)
  let so := pullback.snd (post (φ ∘ c.m.obj) p) (pre (p.obj ∘ φ) c.m)
  let so' := pullback.snd (post ((u₀.obj ∘ φ) ∘ c.m.obj) p') (pre (p'.obj ∘ (u₀.obj ∘ φ)) c.m)
  let fi := pullback.fst (post (attachingLabels c φ a) p) (pre (p.obj ∘ cellLabels c φ a) (g (c.π a)))
  let fi' := pullback.fst (post (attachingLabels c (u₀.obj ∘ φ) a) p')
    (pre (p'.obj ∘ cellLabels c (u₀.obj ∘ φ) a) (g (c.π a)))
  let si := pullback.snd (post (attachingLabels c φ a) p) (pre (p.obj ∘ cellLabels c φ a) (g (c.π a)))
  let si' := pullback.snd (post (attachingLabels c (u₀.obj ∘ φ) a) p')
    (pre (p'.obj ∘ cellLabels c (u₀.obj ∘ φ) a) (g (c.π a)))
  apply pullback.hom_ext
  · let old := oldCellProjection c φ a
    let old' := oldCellProjection c (u₀.obj ∘ φ) a
    let up := post (φ ∘ c.m.obj) u₀
    let up' := post (attachingLabels c φ a) u₀
    have hm : m ≫ fo' = fo ≫ up := enrichedMatchingTargetMap_fst c.m w φ
    have hm' : m' ≫ fi' = fi ≫ up' := enrichedMatchingTargetMap_fst (g (c.π a)) w (cellLabels c φ a)
    have hz : z ≫ fi = fo ≫ old := matchingCellProjection_fst c φ p a
    have hz' : z' ≫ fi' = fo' ≫ old' := matchingCellProjection_fst c (u₀.obj ∘ φ) p' a
    have he : old ≫ up' = up ≫ old' := restriction_post _ u₀ (attachingLabels_eq c φ a)
    change (m ≫ z') ≫ fi' = (z ≫ m') ≫ fi'
    calc
      _ = m ≫ (z' ≫ fi') := Category.assoc ..
      _ = m ≫ (fo' ≫ old') := congrArg (m ≫ ·) hz'
      _ = (m ≫ fo') ≫ old' := (Category.assoc ..).symm
      _ = (fo ≫ up) ≫ old' := congrArg (· ≫ old') hm
      _ = fo ≫ (up ≫ old') := Category.assoc ..
      _ = fo ≫ (old ≫ up') := congrArg (fo ≫ ·) he.symm
      _ = (fo ≫ old) ≫ up' := (Category.assoc ..).symm
      _ = (z ≫ fi) ≫ up' := congrArg (· ≫ up') hz.symm
      _ = z ≫ (fi ≫ up') := Category.assoc ..
      _ = z ≫ (m' ≫ fi') := congrArg (z ≫ ·) hm'.symm
      _ = _ := (Category.assoc ..).symm
  · let old := newCellProjection c (p.obj ∘ φ) a
    let old' := newCellProjection c (p'.obj ∘ (u₀.obj ∘ φ)) a
    let up := postTransport v₀ (p.obj ∘ φ) (p'.obj ∘ (u₀.obj ∘ φ)) (targetLabel_eq w φ)
    let up' := postTransport v₀ (p.obj ∘ cellLabels c φ a) (p'.obj ∘ (u₀.obj ∘ cellLabels c φ a))
      (targetLabel_eq w (cellLabels c φ a))
    have hm : m ≫ so' = so ≫ up := enrichedMatchingTargetMap_snd c.m w φ
    have hm' : m' ≫ si' = si ≫ up' := enrichedMatchingTargetMap_snd (g (c.π a)) w (cellLabels c φ a)
    have hz : z ≫ si = so ≫ old := matchingCellProjection_snd c φ p a
    have hz' : z' ≫ si' = so' ≫ old' := matchingCellProjection_snd c (u₀.obj ∘ φ) p' a
    have he : old ≫ up' = up ≫ old' := pre_postTransport (c.cofan₂.inj a) v₀ (targetLabel_eq w φ)
    change (m ≫ z') ≫ si' = (z ≫ m') ≫ si'
    calc
      _ = m ≫ (z' ≫ si') := Category.assoc ..
      _ = m ≫ (so' ≫ old') := congrArg (m ≫ ·) hz'
      _ = (m ≫ so') ≫ old' := (Category.assoc ..).symm
      _ = (so ≫ up) ≫ old' := congrArg (· ≫ old') hm
      _ = so ≫ (up ≫ old') := Category.assoc ..
      _ = so ≫ (old ≫ up') := congrArg (so ≫ ·) he.symm
      _ = (so ≫ old) ≫ up' := (Category.assoc ..).symm
      _ = (z ≫ si) ≫ up' := congrArg (· ≫ up') hz.symm
      _ = z ≫ (si ≫ up') := Category.assoc ..
      _ = z ≫ (m' ≫ si') := congrArg (z ≫ ·) hm'.symm
      _ = _ := (Category.assoc ..).symm

end CellMaps

section TransportFan

variable {I : Type w} {A B : I → SSet.{u}} {c : Fan A} (hc : IsLimit c) (e : ∀ a, A a ≅ B a)

/-- Transporting the original components of a supplied limit fan along
isomorphisms retains its limit universal property. -/
def fanOfCoordinateIsos : IsLimit (Fan.mk c.pt (fun a ↦ c.proj a ≫ (e a).hom)) :=
  Fan.IsLimit.mk _ (fun s ↦ Fan.IsLimit.lift hc (fun a ↦ s.proj a ≫ (e a).inv)) (by
    intro s a
    change Fan.IsLimit.lift hc (fun a ↦ s.proj a ≫ (e a).inv) ≫ c.proj a ≫ (e a).hom = s.proj a
    rw [← Category.assoc, Fan.IsLimit.fac, Category.assoc, Iso.inv_hom_id, Category.comp_id]) (by
    intro s m hm
    apply Fan.IsLimit.hom_ext hc
    intro a
    rw [Fan.IsLimit.fac]
    apply (cancel_mono (e a).hom).1
    rw [Category.assoc (s.proj a), Iso.inv_hom_id, Category.comp_id]
    exact hm a)

end TransportFan

section WalkingProducts

variable {α : Type v} {K L : α → SSet.{u}} {r : ∀ a, K a ⟶ L a} {X Y C D : SCat.{u}} {f : X ⟶ Y}
  (c : AttachCells.{w} (fun a ↦ walkingSimplicialArrow.map (r a)) f) (φ : c.cofan₂.pt → C) (p : C ⟶ D)

/-- The coefficient hom of an original new cell at its two actual labels. -/
abbrev cellHom (a : c.ι) : SSet.{u} := cellLabels c φ a .source ⟶[SSet] cellLabels c φ a .target

/-- The actual coefficient target map of an original cell. -/
abbrev batchCellHomMap (a : c.ι) := cellHomMap p (cellLabels c φ a)

/-- Evaluate a family on a new cell's actual forward hom. -/
abbrev walkingNewProjection (a : c.ι) : space φ ⟶ (ihom (L (c.π a))).obj (cellHom c φ a) :=
  newCellProjection c φ a ≫ (walkingArrowIso (cellLabels c φ a)).hom

/-- The original new mapping space is a product of actual forward hom powers. -/
abbrev walkingNewFan : Fan (fun a : c.ι ↦ (ihom (L (c.π a))).obj (cellHom c φ a)) :=
  Fan.mk (space φ) (walkingNewProjection c φ)

/-- The product fan of actual forward homs is a limit. -/
def walkingNewFanIsLimit : IsLimit (walkingNewFan c φ) :=
  fanOfCoordinateIsos (newCellFanIsLimit c φ) (fun a ↦ walkingArrowIso (cellLabels c φ a))

/-- Evaluate the aggregate matching pair in the coefficient matching object
of the original cell. -/
abbrev walkingMatchingProjection (a : c.ι) : enrichedMatching c.m p φ ⟶
    KanGeneratorSquare.matching (r (c.π a)) (batchCellHomMap c φ p a) :=
  matchingCellProjection c φ p a ≫ (walkingMatchingIso (r (c.π a)) p (cellLabels c φ a)).hom

/-- The product fan of the actual matching objects on all original cells. -/
abbrev walkingMatchingFan : Fan (fun a : c.ι ↦ KanGeneratorSquare.matching (r (c.π a)) (batchCellHomMap c φ p a)) :=
  Fan.mk (enrichedMatching c.m p φ) (walkingMatchingProjection c φ p)

/-- The coefficient matching fan is a limit, using the supplied enriched
coproducts rather than any newly chosen coproducts. -/
def walkingMatchingFanIsLimit : IsLimit (walkingMatchingFan c φ p) :=
  fanOfCoordinateIsos (matchingCellFanIsLimit c φ p) (fun a ↦ walkingMatchingIso (r (c.π a)) p (cellLabels c φ a))

/-- The original aggregate comparison carries the exact coefficient map of
each individual cell. -/
theorem walkingMatchingProjection_comparison (a : c.ι) : enrichedComparison c.m p φ ≫ walkingMatchingProjection c φ p a =
    walkingNewProjection c φ a ≫ KanGeneratorSquare.comparison (r (c.π a)) (batchCellHomMap c φ p a) := by
  rw [walkingMatchingProjection, ← Category.assoc, matchingCellProjection_comparison, Category.assoc,
    walkingComparison, ← Category.assoc]

/-- Kan coefficient sources give a Kan new-piece space, as the actual product
of their powers. -/
theorem walkingNew_kan (h : ∀ x y : C, (x ⟶[SSet] y).KanComplex) : (space φ).KanComplex := by
  apply kanComplex_of_limit_fan (walkingNewFanIsLimit c φ)
  intro a
  let _ : (cellHom c φ a).KanComplex := h _ _
  infer_instance

/-- Kan source and target homs give a Kan aggregate matching space. -/
theorem walkingMatching_kan (hm : ∀ a, Mono (r a)) (hC : ∀ x y : C, (x ⟶[SSet] y).KanComplex)
    (hD : ∀ x y : D, (x ⟶[SSet] y).KanComplex) : (enrichedMatching c.m p φ).KanComplex := by
  apply kanComplex_of_limit_fan (walkingMatchingFanIsLimit c φ p)
  intro a
  let _ := hm (c.π a)
  let _ : (cellHom c φ a).KanComplex := hC _ _
  let _ : (p.obj (cellLabels c φ a .source) ⟶[SSet] p.obj (cellLabels c φ a .target)).KanComplex := hD _ _
  exact KanGeneratorSquare.matching_kan (r (c.π a)) (batchCellHomMap c φ p a)

/-- The actual aggregate comparison is fibrational when every attaching hom
map is mono and the target maps on original homs are fibrations. -/
theorem walkingComparison_fibration (hm : ∀ a, Mono (r a)) (hp : ∀ x y : C, Fibration (p.map x y)) :
    Fibration (enrichedComparison c.m p φ) :=
  fibration_of_limit_fans (walkingNewFanIsLimit c φ) (walkingMatchingFanIsLimit c φ p)
    (enrichedComparison c.m p φ) (fun a ↦ KanGeneratorSquare.comparison (r (c.π a)) (batchCellHomMap c φ p a))
    (walkingMatchingProjection_comparison c φ p) (fun a ↦ by
      let _ := hm (c.π a)
      let _ : Fibration (batchCellHomMap c φ p a) := hp _ _
      exact fibration_pullbackObjObjπ _)


section WalkingTarget

variable {C' D' : SCat.{u}} {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p')

/-- Each new-cell projection changes by postcomposition on its actual
original coefficient hom. -/
theorem walkingNewProjection_target (a : c.ι) : post φ u₀ ≫ walkingNewProjection c (u₀.obj ∘ φ) a =
    walkingNewProjection c φ a ≫ (ihom (L (c.π a))).map (u₀.map (cellLabels c φ a .source)
      (cellLabels c φ a .target)) := by
  let i := c.cofan₂.inj a
  let e := walkingArrowIso (D := C) (cellLabels c φ a)
  let e' := walkingArrowIso (D := C') (cellLabels c (u₀.obj ∘ φ) a)
  let up := (ihom (L (c.π a))).map (u₀.map (cellLabels c φ a .source) (cellLabels c φ a .target))
  change post φ u₀ ≫ (pre (u₀.obj ∘ φ) i ≫ e'.hom) = (pre φ i ≫ e.hom) ≫ up
  calc
    _ = (post φ u₀ ≫ pre (u₀.obj ∘ φ) i) ≫ e'.hom := (Category.assoc ..).symm
    _ = (pre φ i ≫ post (φ ∘ i.obj) u₀) ≫ e'.hom := congrArg (· ≫ e'.hom) (pre_post i u₀ φ).symm
    _ = pre φ i ≫ (post (φ ∘ i.obj) u₀ ≫ e'.hom) := Category.assoc ..
    _ = pre φ i ≫ (e.hom ≫ up) := congrArg (pre φ i ≫ ·) (walkingArrowIso_post (cellLabels c φ a) u₀)
    _ = _ := (Category.assoc ..).symm

/-- Each matching projection changes by the actual comparison of its original
coefficient matching object. -/
theorem walkingMatchingProjection_target (a : c.ι) : enrichedMatchingTargetMap c.m w φ ≫
    walkingMatchingProjection c (u₀.obj ∘ φ) p' a = walkingMatchingProjection c φ p a ≫
      KanGeneratorSquare.vertical (r (c.π a)) (targetHomSquare w (cellLabels c φ a .source)
        (cellLabels c φ a .target)) := by
  let z := matchingCellProjection c φ p a
  let z' := matchingCellProjection c (u₀.obj ∘ φ) p' a
  let m := enrichedMatchingTargetMap c.m w φ
  let m' := enrichedMatchingTargetMap (walkingSimplicialArrow.map (r (c.π a))) w (cellLabels c φ a)
  let e := walkingMatchingIso (r (c.π a)) p (cellLabels c φ a)
  let e' := walkingMatchingIso (r (c.π a)) p' (cellLabels c (u₀.obj ∘ φ) a)
  let v := KanGeneratorSquare.vertical (r (c.π a)) (targetHomSquare w (cellLabels c φ a .source)
      (cellLabels c φ a .target))
  change m ≫ (z' ≫ e'.hom) = (z ≫ e.hom) ≫ v
  calc
    _ = (m ≫ z') ≫ e'.hom := (Category.assoc ..).symm
    _ = (z ≫ m') ≫ e'.hom := congrArg (· ≫ e'.hom) (matchingCellProjection_target c φ w a)
    _ = z ≫ (m' ≫ e'.hom) := Category.assoc ..
    _ = z ≫ (e.hom ≫ v) := congrArg (z ≫ ·) (walkingMatchingIso_target w (r (c.π a)) (cellLabels c φ a))
    _ = _ := (Category.assoc ..).symm

/-- The upper target map induces a homotopy equivalence on the entire new
mapping space if the original coefficient hom maps are homotopy equivalences. -/
theorem walkingNewTarget_inverse (hu : ∀ x y : C, HasSimplicialHomotopyInverse (u₀.map x y)) :
    HasSimplicialHomotopyInverse (post φ u₀) :=
  hasSimplicialHomotopyInverse_of_limit_fans (walkingNewFanIsLimit c φ) (walkingNewFanIsLimit c (u₀.obj ∘ φ))
    (post φ u₀) (fun a ↦ (ihom (L (c.π a))).map (u₀.map (cellLabels c φ a .source) (cellLabels c φ a .target)))
    (walkingNewProjection_target (u₀ := u₀) c φ) (fun a ↦ KanGeneratorSquare.power_homotopyInverse (L (c.π a))
      (hu (cellLabels c φ a .source) (cellLabels c φ a .target)))

/-- The actual aggregate matching target map is homotopy invertible by the
componentwise Kan matching comparison. -/
theorem walkingMatchingTarget_inverse (localData : RelativeBoundaryDiagram.LocalKanComparison w) :
    HasSimplicialHomotopyInverse (enrichedMatchingTargetMap c.m w φ) := by
  refine hasSimplicialHomotopyInverse_of_limit_fans (walkingMatchingFanIsLimit c φ p)
    (walkingMatchingFanIsLimit c (u₀.obj ∘ φ) p') (enrichedMatchingTargetMap c.m w φ)
    (fun a ↦ KanGeneratorSquare.vertical (r (c.π a)) (targetHomSquare w
      (cellLabels c φ a .source) (cellLabels c φ a .target))) (walkingMatchingProjection_target c φ w) ?_
  intro a
  let x := cellLabels c φ a .source
  let y := cellLabels c φ a .target
  let _ : Fibration (batchCellHomMap c φ p a) := localData.sourceFibration x y
  let _ : Fibration (p'.map (u₀.obj x) (u₀.obj y)) := localData.targetFibration _ _
  let _ : (x ⟶[SSet] y).KanComplex := localData.sourceKan _ _
  let _ : (p.obj x ⟶[SSet] p.obj y).KanComplex := localData.lowerKan _ _
  let _ : (u₀.obj x ⟶[SSet] u₀.obj y).KanComplex := localData.targetKan _ _
  let _ : (p'.obj (u₀.obj x) ⟶[SSet] p'.obj (u₀.obj y)).KanComplex := localData.lowerTargetKan _ _
  exact KanCellSuccessor.matching_inverse (r (c.π a)) (batchCellHomMap c φ p a) (targetHomSquare w x y)
    (localData.upperInverse x y) (localData.lowerInverse x y)

end WalkingTarget

end WalkingProducts
end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
