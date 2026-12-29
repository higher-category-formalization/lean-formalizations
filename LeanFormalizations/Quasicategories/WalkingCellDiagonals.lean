module

public import LeanFormalizations.Quasicategories.SimplicialWalkingArrow
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Strict lifts at an enriched walking-arrow attachment

Attaching `[1]_L` along `[1]_K` replaces the choice of an extension functor by the
choice of one forward-hom map out of `L`. We keep both the old functor and the target
functor fixed. This is a successor step for the strict-relative-extension approach to
[HTT A.3.2.24](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3582-L3645);
it involves no assumption that unrestricted mapping spaces are fibrant.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.WalkingCellDiagonals

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section

section Pushout

variable {E : Type*} [Category* E] {U V A B C D : E}
  {i : U ⟶ V} {a : U ⟶ A} {b : V ⟶ B} {j : A ⟶ B}
  (h : IsPushout i a b j) {t : A ⟶ C} {p : C ⟶ D} {s : B ⟶ D} (q : CommSq t j p s)

include h q in
/-- The prescribed square restricted to the new cell. -/
theorem cellSquare : CommSq (a ≫ t) i p (b ≫ s) :=
  ⟨by rw [Category.assoc, q.w, ← Category.assoc, ← h.w, Category.assoc]⟩

/-- The pushout identifies *all chosen* lifts, not only their nonemptiness. -/
def restrictEquiv : q.LiftStruct ≃ (cellSquare h q).LiftStruct where
  toFun d := ⟨b ≫ d.l, by rw [← Category.assoc, h.w, Category.assoc, d.fac_left],
    by rw [Category.assoc, d.fac_right]⟩
  invFun d := ⟨h.desc d.l t d.fac_left, h.inr_desc .., by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc, d.fac_right]
    · rw [← Category.assoc, h.inr_desc, q.w]⟩
  left_inv d := by
    apply CommSq.LiftStruct.ext
    apply h.hom_ext
    · exact h.inl_desc ..
    · exact (h.inr_desc ..).trans d.fac_left.symm
  right_inv d := CommSq.LiftStruct.ext (h.inl_desc ..)

end Pushout

section Walking

set_option backward.isDefEq.respectTransparency false

variable {K L : SSet.{u}} {C D : SCat.{u}} {i : K ⟶ L} {t : asSCat K ⟶ C}
  {p : C ⟶ D} {s : asSCat L ⟶ D} (q : CommSq t (walkingSimplicialArrow.map i) p s)

/-- Mark both endpoint images without requiring them to be distinct. -/
abbrev Marked {N : SSet.{u}} {E : SCat.{u}} (x y : E) :=
  MarkedEnrichedFunctor (A := asSCat N) .source .target x y

/-- Restrict a marked generator. -/
def preMarked {N M : SSet.{u}} (f : N ⟶ M) {E : SCat.{u}} {x y : E}
    (l : Marked (N := M) x y) : Marked (N := N) x y :=
  ⟨walkingSimplicialArrow.map f ≫ l.val, l.property⟩

/-- Send both marks along the target functor. -/
def postMarked {N : SSet.{u}} {E F : SCat.{u}} (f : E ⟶ F) {x y : E}
    (l : Marked (N := N) x y) : Marked (N := N) (f.obj x) (f.obj y) :=
  ⟨l.val ≫ f, congrArg f.obj l.property.1, congrArg f.obj l.property.2⟩

/-- Evaluating after a target change uses its actual hom map. -/
theorem eval_post {N : SSet.{u}} {E F : SCat.{u}} (f : E ⟶ F) {x y : E}
    (l : Marked (N := N) x y) :
    markedFunctorEquiv N _ _ (postMarked f l) = markedFunctorEquiv N _ _ l ≫ f.map x y := by
  have eq := homMap_comp (F := l.val) (G := f) (H := l.val ≫ f) rfl l.property.1 l.property.2
    rfl rfl (congrArg f.obj l.property.1) (congrArg f.obj l.property.2)
  change homMap l.val l.property.1 l.property.2 ≫ (f.map x y ≫ 𝟙 _) = _ at eq
  rw [Category.comp_id (f.map x y)] at eq
  exact eq.symm

/-- The given upper functor with its own endpoint labels. -/
abbrev topMarked (t : asSCat K ⟶ C) : Marked (N := K) (t.obj .source) (t.obj .target) :=
  ⟨t, rfl, rfl⟩

/-- Mark the lower functor using the endpoint equations of the original square. -/
def bottomMarked : Marked (N := L) (p.obj (t.obj .source)) (p.obj (t.obj .target)) :=
  ⟨s, (congrArg (fun f : asSCat K ⟶ D ↦ f.obj .source) q.w).symm,
    (congrArg (fun f : asSCat K ⟶ D ↦ f.obj .target) q.w).symm⟩

/-- The new generator's lower map, transported to the specified target endpoints. -/
def bottomMap : L ⟶ (p.obj (t.obj .source) ⟶[SSet] p.obj (t.obj .target)) :=
  markedFunctorEquiv L _ _ (bottomMarked q)

/-- The square on the original forward hom; the two attaching objects may coincide. -/
theorem homSquare : CommSq (t.map .source .target) i (p.map (t.obj .source) (t.obj .target)) (bottomMap q) := by
  have e : postMarked p (topMarked t) = preMarked i (bottomMarked q) := Subtype.ext q.w
  have w := congrArg (markedFunctorEquiv K _ _) e
  rw [eval_post] at w
  exact ⟨by simpa only [bottomMap, markedFunctorEquiv_apply, homMap, topMarked, eqToHom_refl, Category.comp_id]
    using w.trans (markedFunctorEquiv_precomp i _ _ (bottomMarked q))⟩

/-- The old triangle forces both endpoint assignments of the diagonal. -/
def liftMarked (d : q.LiftStruct) : Marked (N := L) (t.obj .source) (t.obj .target) :=
  ⟨d.l, congrArg (fun f : asSCat K ⟶ C ↦ f.obj .source) d.fac_left,
    congrArg (fun f : asSCat K ⟶ C ↦ f.obj .target) d.fac_left⟩

/-- Read the chosen enriched diagonal at the two actual attaching endpoints. -/
def forwardMap (d : q.LiftStruct) : L ⟶ (t.obj .source ⟶[SSet] t.obj .target) :=
  markedFunctorEquiv L _ _ (liftMarked q d)

/-- Evaluate a lift, including its two triangle equations. -/
def readLift (d : q.LiftStruct) : (homSquare q).LiftStruct :=
  ⟨forwardMap q d, by
    have e : preMarked i (liftMarked q d) = topMarked t := Subtype.ext d.fac_left
    have w := (markedFunctorEquiv_precomp i _ _ (liftMarked q d)).symm.trans
      (congrArg (markedFunctorEquiv K _ _) e)
    simpa only [forwardMap, markedFunctorEquiv_apply, homMap, topMarked, eqToHom_refl, Category.comp_id] using w,
    by
      have e : postMarked p (liftMarked q d) = bottomMarked q := Subtype.ext d.fac_right
      exact (eval_post p _).symm.trans (congrArg (markedFunctorEquiv L _ _) e)⟩

/-- Assemble the marked functor classified by a simplicial lift. -/
def makeLift (d : (homSquare q).LiftStruct) : q.LiftStruct := by
  let l := (markedFunctorEquiv L (t.obj .source) (t.obj .target)).symm d.l
  have hl : markedFunctorEquiv L _ _ l = d.l := Equiv.apply_symm_apply ..
  refine ⟨l.val, congrArg Subtype.val (show preMarked i l = topMarked t from ?_),
    congrArg Subtype.val (show postMarked p l = bottomMarked q from ?_)⟩
  · apply (markedFunctorEquiv K _ _).injective
    rw [show markedFunctorEquiv K _ _ (preMarked i l) = i ≫ markedFunctorEquiv L _ _ l
      from markedFunctorEquiv_precomp i _ _ l, hl]
    simpa only [markedFunctorEquiv_apply, homMap, topMarked, eqToHom_refl, Category.comp_id] using d.fac_left
  · apply (markedFunctorEquiv L _ _).injective
    rw [eval_post, hl]; exact d.fac_right

/-- Reconstruct the enriched diagonal from its forward hom with both triangles prescribed. -/
def walkingEquiv : q.LiftStruct ≃ (homSquare q).LiftStruct where
  toFun := readLift q
  invFun := makeLift q
  left_inv d := CommSq.LiftStruct.ext <| congrArg Subtype.val
    ((markedFunctorEquiv L _ _).symm_apply_apply (liftMarked q d))
  right_inv d := CommSq.LiftStruct.ext <| (markedFunctorEquiv L _ _).apply_symm_apply d.l

end Walking

/-- The strict extensions of the given functor over one attached cell are classified by
simplicial diagonals on that cell with the *given* attaching and target maps. -/
def attachmentEquiv {K L : SSet.{u}} {A B C D : SCat.{u}} {i : K ⟶ L}
    {a : asSCat K ⟶ A} {b : asSCat L ⟶ B} {j : A ⟶ B}
    (h : IsPushout (walkingSimplicialArrow.map i) a b j) {t : A ⟶ C} {p : C ⟶ D} {s : B ⟶ D}
    (q : CommSq t j p s) : q.LiftStruct ≃ (homSquare (cellSquare h q)).LiftStruct :=
  (restrictEquiv h q).trans (walkingEquiv (cellSquare h q))

section TargetChange

/-- Postcompose a chosen diagonal along a commuting square of targets. -/
def mapLift {E : Type*} [Category* E] {A B C D C' D' : E}
    {t : A ⟶ C} {j : A ⟶ B} {p : C ⟶ D} {s : B ⟶ D}
    (q : CommSq t j p s) {f : C ⟶ C'} {p' : C' ⟶ D'} {g : D ⟶ D'}
    (r : CommSq f p p' g) (d : q.LiftStruct) : (q.horiz_comp r).LiftStruct :=
  ⟨d.l ≫ f, by rw [← Category.assoc, d.fac_left],
    by rw [Category.assoc, r.w, ← Category.assoc, d.fac_right]⟩

variable {K L : SSet.{u}} {A B C D : SCat.{u}} {i : K ⟶ L}
  {a : asSCat K ⟶ A} {b : asSCat L ⟶ B} {j : A ⟶ B}
  (h : IsPushout (walkingSimplicialArrow.map i) a b j) {t : A ⟶ C} {p : C ⟶ D} {s : B ⟶ D}
  (q : CommSq t j p s)

/-- Evaluation uses the restriction of the actual extension to the new leg. -/
theorem attachmentEquiv_apply (d : q.LiftStruct) :
    (attachmentEquiv h q d).l = homMap (b ≫ d.l)
      (liftMarked _ (restrictEquiv h q d)).property.1 (liftMarked _ (restrictEquiv h q d)).property.2 := rfl

/-- Gluing recovers the specified old functor on the nose. -/
theorem glue_old (d : (homSquare (cellSquare h q)).LiftStruct) :
    j ≫ ((attachmentEquiv h q).symm d).l = t := ((attachmentEquiv h q).symm d).fac_left

/-- The restriction to the new leg is precisely the marked functor classified by the input hom map. -/
theorem glue_new (d : (homSquare (cellSquare h q)).LiftStruct) :
    b ≫ ((attachmentEquiv h q).symm d).l =
      ((markedFunctorEquiv L ((a ≫ t).obj .source) ((a ≫ t).obj .target)).symm d.l).val :=
  h.inl_desc ..

/-- Any commuting comparison of target arrows takes the classified hom-coordinate to its
postcomposition by the upper functor. This includes restrictions between powered targets. -/
theorem attachmentEquiv_mapLift {C' D' : SCat.{u}} {f : C ⟶ C'} {p' : C' ⟶ D'} {g : D ⟶ D'}
    (r : CommSq f p p' g) (d : q.LiftStruct) :
    (attachmentEquiv h (q.horiz_comp r) (mapLift q r d)).l =
      (attachmentEquiv h q d).l ≫ f.map ((a ≫ t).obj .source) ((a ≫ t).obj .target) := by
  let m := liftMarked _ (restrictEquiv h q d)
  let n := liftMarked _ (restrictEquiv h (q.horiz_comp r) (mapLift q r d))
  have e := homMap_comp (F := b ≫ d.l) (G := f) (H := b ≫ (d.l ≫ f)) (Category.assoc b d.l f)
    m.property.1 m.property.2 rfl rfl n.property.1 n.property.2
  change _ ≫ (f.map ((a ≫ t).obj .source) ((a ≫ t).obj .target) ≫ 𝟙 _) = _ at e
  rw [Category.comp_id] at e
  exact e.symm

end TargetChange

end
end LeanFormalizations.Quasicategories.WalkingCellDiagonals
