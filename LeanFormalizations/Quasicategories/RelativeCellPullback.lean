module

public import LeanFormalizations.Quasicategories.FixedFamilyColimits
public import LeanFormalizations.Quasicategories.KanGeneratorSquare

/-!
# Strict relative extensions at a simplicial-category attachment

The strict extension space after a supplied pushout is the pullback of the
old extension space and the mapping space of the new piece over their
matching data. For a walking-arrow attachment, the walking-arrow evaluation
isomorphisms identify the matching data with the original Leibniz cotensor
matching object, using the two attaching labels in the target. This is the
successor stage of the corrected relative extension argument for HTT
A.3.2.24 (printed p. 868).
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A B C D P : SCat.{u}} {k : A ⟶ B} {p : C ⟶ D} {φ : B → C}

/-- The given strict source triangle as an equality of parameterized maps. -/
theorem strictExtension_pre (b : RelativeBoundary k p φ) {T : SSet.{u}}
    (m : T ⟶ strictExtensionSpace b) :
    (m ≫ strictExtensionForget b) ≫ pre φ k = constantMap T b.old b.old_obj := by
  apply represent_hom_ext
  rw [represent_pre, ← strictExtensionEquiv_forget, represent_constantMap]
  exact (strictExtensionEquiv b T m).property.1

/-- The given strict target triangle as an equality of parameterized maps. -/
theorem strictExtension_post (b : RelativeBoundary k p φ) {T : SSet.{u}}
    (m : T ⟶ strictExtensionSpace b) :
    (m ≫ strictExtensionForget b) ≫ post φ p = constantMap T b.lower b.lower_obj := by
  apply represent_hom_ext
  rw [represent_post, ← strictExtensionEquiv_forget, represent_constantMap]
  exact (strictExtensionEquiv b T m).property.2

/-- Maps to the strict extension space are determined by their underlying maps
into the original fixed-object mapping space. -/
theorem strictExtension_hom_ext (b : RelativeBoundary k p φ) {T : SSet.{u}}
    {m n : T ⟶ strictExtensionSpace b} (h : m ≫ strictExtensionForget b = n ≫ strictExtensionForget b) :
    m = n := pullback.hom_ext h (toUnit_unique _ _)

/-- A map to the fixed-object space satisfying the two original equations gives
a map into the actual strict extension pullback. -/
@[expose] def strictExtensionOfMap (b : RelativeBoundary k p φ) {T : SSet.{u}} (m : T ⟶ space φ)
    (h₁ : m ≫ pre φ k = constantMap T b.old b.old_obj)
    (h₂ : m ≫ post φ p = constantMap T b.lower b.lower_obj) : T ⟶ strictExtensionSpace b :=
  pullback.lift m (toUnit T) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, restrictionPair, boundaryPoint, lift_fst]
      exact h₁.trans (constantMap_natural (toUnit T) b.old b.old_obj).symm
    · simp only [Category.assoc, restrictionPair, boundaryPoint, lift_snd]
      exact h₂.trans (constantMap_natural (toUnit T) b.lower b.lower_obj).symm)

@[reassoc (attr := simp)] theorem strictExtensionOfMap_forget (b : RelativeBoundary k p φ) {T : SSet.{u}}
    (m : T ⟶ space φ) (h₁ : m ≫ pre φ k = constantMap T b.old b.old_obj)
    (h₂ : m ≫ post φ p = constantMap T b.lower b.lower_obj) :
    strictExtensionOfMap b m h₁ h₂ ≫ strictExtensionForget b = m := pullback.lift_fst ..

/-- Restriction along the identity functor is the identity on the fixed-object space. -/
theorem pre_id (φ : A → C) : pre φ (𝟙 A) = 𝟙 (space φ) :=
  (restriction_rfl (𝟙 A) φ).symm.trans (restriction_id φ)

/-- Source restriction along composites at their literal object functions. -/
theorem pre_comp {φ' : P → C} (f : A ⟶ B) (g : B ⟶ P) :
    pre φ' g ≫ pre (φ' ∘ g.obj) f = pre φ' (f ≫ g) := by
  have h := restriction_comp f g (φ := φ') (ψ := φ' ∘ g.obj) (χ := (φ' ∘ g.obj) ∘ f.obj) rfl rfl
  rw [restriction_rfl, restriction_rfl] at h
  change _ = restriction (f ≫ g) φ' (φ' ∘ (f ≫ g).obj) rfl at h
  rwa [restriction_rfl] at h

/-- Source restriction and target postcomposition at literal object functions. -/
theorem pre_post (f : A ⟶ B) (p : C ⟶ D) (φ : B → C) :
    pre φ f ≫ post (φ ∘ f.obj) p = post φ p ≫ pre (p.obj ∘ φ) f := by
  have h := restriction_post f p (φ := φ) (ψ := φ ∘ f.obj) rfl
  change restriction f φ _ rfl ≫ post _ p = post _ p ≫
    restriction f (p.obj ∘ φ) ((p.obj ∘ φ) ∘ f.obj) rfl at h
  simpa only [restriction_rfl] using h

variable {φ' : P → C} (j : B ⟶ P)

/-- The strict boundary for the old stage: the same old-source functor and the
restriction of the prescribed lower functor along the actual stage map. -/
@[expose] def shrinkBoundary (b : RelativeBoundary (k ≫ j) p φ') : RelativeBoundary k p (φ' ∘ j.obj) where
  old := b.old
  lower := j ≫ b.lower
  old_obj := b.old_obj
  lower_obj := congrArg (· ∘ j.obj) b.lower_obj

/-- Restriction of the original strict extension along the actual stage map. -/
@[expose] def stageRestriction (b : RelativeBoundary (k ≫ j) p φ') :
    strictExtensionSpace b ⟶ strictExtensionSpace (shrinkBoundary j b) :=
  strictExtensionOfMap (shrinkBoundary j b) (strictExtensionForget b ≫ pre φ' j) (by
    rw [Category.assoc, pre_comp]
    have e := strictExtension_pre b (𝟙 (strictExtensionSpace b))
    rw [Category.id_comp] at e
    exact e) (by
    rw [Category.assoc, pre_post, ← Category.assoc]
    have h := strictExtension_post b (𝟙 (strictExtensionSpace b))
    rw [Category.id_comp] at h
    rw [h]
    exact constantMap_pre _ b.lower b.lower_obj j)

/-- The restriction of strict extensions has the original underlying source restriction. -/
@[reassoc (attr := simp)] theorem stageRestriction_forget (b : RelativeBoundary (k ≫ j) p φ') :
    stageRestriction j b ≫ strictExtensionForget (shrinkBoundary j b) = strictExtensionForget b ≫ pre φ' j :=
  strictExtensionOfMap_forget ..

/-- The classified family restricts by the actual enriched stage functor. -/
theorem stageRestriction_family (b : RelativeBoundary (k ≫ j) p φ') {T : SSet.{u}}
    (m : T ⟶ strictExtensionSpace b) :
    (strictExtensionEquiv (shrinkBoundary j b) T (m ≫ stageRestriction j b)).val.val =
      j ≫ (strictExtensionEquiv b T m).val.val := by
  rw [strictExtensionEquiv_forget, strictExtensionEquiv_forget, Category.assoc,
    stageRestriction_forget, ← Category.assoc, represent_pre]
  rfl

section Matching

variable {U V W R : SCat.{u}} {f : U ⟶ V} {g : U ⟶ W} {i : V ⟶ P} {j' : W ⟶ P}
  {k' : R ⟶ W} {p : C ⟶ D} {φ' : P → C}

/-- The generic matching object of a source functor and target functor, using
actual restriction and postcomposition in the fixed-object mapping spaces. -/
abbrev enrichedMatching (f : U ⟶ V) (p : C ⟶ D) (labels : V → C) :=
  pullback (post (labels ∘ f.obj) p) (pre (p.obj ∘ labels) f)

/-- Compare a possible family on the whole new piece with its shared-source
restriction and its image under the target functor. -/
abbrev enrichedComparison (f : U ⟶ V) (p : C ⟶ D) (labels : V → C) :
    space labels ⟶ enrichedMatching f p labels :=
  pullback.lift (pre labels f) (post labels p) (pre_post f p labels)

@[reassoc (attr := simp)] theorem enrichedComparison_fst (f : U ⟶ V) (p : C ⟶ D) (labels : V → C) :
    enrichedComparison f p labels ≫ pullback.fst _ _ = pre labels f := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem enrichedComparison_snd (f : U ⟶ V) (p : C ⟶ D) (labels : V → C) :
    enrichedComparison f p labels ≫ pullback.snd _ _ = post labels p := pullback.lift_snd ..

variable (h : IsPushout f g i j') (b : RelativeBoundary (k' ≫ j') p φ')

/-- The restriction from the old stage to the shared source, with the object
labels identified by the original pushout equation. -/
abbrev oldSharedRestriction (φ' : P → C) : space (φ' ∘ j'.obj) ⟶ space ((φ' ∘ i.obj) ∘ f.obj) :=
  restriction g (φ' ∘ j'.obj) ((φ' ∘ i.obj) ∘ f.obj)
    (congrArg (fun q : U ⟶ P ↦ φ' ∘ q.obj) h.w.symm)

/-- The original strict extension on the smaller stage, evaluated on the
shared attaching source. -/
abbrev oldCoordinate : strictExtensionSpace (shrinkBoundary j' b) ⟶ space ((φ' ∘ i.obj) ∘ f.obj) :=
  strictExtensionForget (shrinkBoundary j' b) ≫ oldSharedRestriction h φ'

/-- The prescribed lower functor on the new piece has the prescribed image labels. -/
theorem lowerPiece_obj : (i ≫ b.lower).obj = p.obj ∘ (φ' ∘ i.obj) :=
  congrArg (· ∘ i.obj) b.lower_obj

/-- The prescribed lower family on the new piece, constant over the old
extension parameter space. -/
abbrev lowerCoordinate : strictExtensionSpace (shrinkBoundary j' b) ⟶ space (p.obj ∘ (φ' ∘ i.obj)) :=
  constantMap _ (i ≫ b.lower) (lowerPiece_obj b)

private theorem constantMap_congr {a a' : A ⟶ C} (e : a = a') {φ : A → C} (ha : a.obj = φ)
    (ha' : a'.obj = φ) (T : SSet.{u}) : constantMap T a ha = constantMap T a' ha' := by
  subst a'
  rfl

/-- The attaching family and prescribed lower family agree on the shared
source after applying the actual target map. This needs only the old strict
extension triangles and the pushout equation. -/
theorem matching_compat : oldCoordinate h b ≫ post ((φ' ∘ i.obj) ∘ f.obj) p =
    lowerCoordinate b ≫ pre (p.obj ∘ (φ' ∘ i.obj)) f := by
  rw [oldCoordinate, Category.assoc, oldSharedRestriction, restriction_post, ← Category.assoc]
  have he := strictExtension_post (shrinkBoundary j' b) (𝟙 (strictExtensionSpace (shrinkBoundary j' b)))
  rw [Category.id_comp] at he
  rw [he, constantMap_restriction, lowerCoordinate, constantMap_pre]
  apply constantMap_congr
  change g ≫ (j' ≫ b.lower) = f ≫ (i ≫ b.lower)
  rw [← Category.assoc, ← Category.assoc, h.w]

/-- The actual matching data associated to an old strict extension. -/
@[expose] def enrichedMatchingData : strictExtensionSpace (shrinkBoundary j' b) ⟶
    enrichedMatching f p (φ' ∘ i.obj) :=
  pullback.lift (oldCoordinate h b) (lowerCoordinate b) (matching_compat h b)

@[reassoc (attr := simp)] theorem enrichedMatchingData_fst :
    enrichedMatchingData h b ≫ pullback.fst _ _ = oldCoordinate h b := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem enrichedMatchingData_snd :
    enrichedMatchingData h b ≫ pullback.snd _ _ = lowerCoordinate b := pullback.lift_snd ..

/-- Read the restriction of the strict extension to the original new piece. -/
abbrev newCoordinate : strictExtensionSpace b ⟶ space (φ' ∘ i.obj) :=
  strictExtensionForget b ≫ pre φ' i

/-- The actual new-piece coordinate and original old-stage restriction give a
commuting square over the matching data. -/
theorem enrichedSuccessor_commSq : CommSq (newCoordinate b) (stageRestriction j' b)
    (enrichedComparison f p (φ' ∘ i.obj)) (enrichedMatchingData h b) := by
  constructor
  apply pullback.hom_ext
  · simp only [Category.assoc, enrichedComparison_fst, enrichedMatchingData_fst, newCoordinate, oldCoordinate]
    rw [← Category.assoc (stageRestriction j' b), stageRestriction_forget, Category.assoc]
    exact congrArg (strictExtensionForget b ≫ ·) (pushoutMapping_isPullback h φ').w
  · simp only [Category.assoc, enrichedComparison_snd, enrichedMatchingData_snd, newCoordinate]
    rw [pre_post, ← Category.assoc]
    have e := strictExtension_post b (𝟙 (strictExtensionSpace b))
    rw [Category.id_comp] at e
    rw [e, constantMap_pre, lowerCoordinate, constantMap_natural]
    rfl

variable {T : SSet.{u}} (m : T ⟶ space (φ' ∘ i.obj))
  (n : T ⟶ strictExtensionSpace (shrinkBoundary j' b))
  (e : m ≫ enrichedComparison f p (φ' ∘ i.obj) = n ≫ enrichedMatchingData h b)

include e in
private theorem matched_source : m ≫ pre (φ' ∘ i.obj) f =
    (n ≫ strictExtensionForget (shrinkBoundary j' b)) ≫ oldSharedRestriction h φ' := by
  have he := congrArg (· ≫ pullback.fst _ _) e
  simpa only [Category.assoc, enrichedComparison_fst, enrichedMatchingData_fst, oldCoordinate] using he

include e in
private theorem matched_target : m ≫ post (φ' ∘ i.obj) p =
    constantMap T (i ≫ b.lower) (lowerPiece_obj b) := by
  have he := congrArg (· ≫ pullback.snd _ _) e
  simpa only [Category.assoc, enrichedComparison_snd, enrichedMatchingData_snd, lowerCoordinate,
    constantMap_natural] using he

private def glueUnderlying : T ⟶ space φ' :=
  (pushoutMapping_isPullback h φ').lift m (n ≫ strictExtensionForget (shrinkBoundary j' b))
    (matched_source h b m n e)

private theorem glueUnderlying_fst : glueUnderlying h b m n e ≫ pre φ' i = m :=
  (pushoutMapping_isPullback h φ').lift_fst ..

private theorem glueUnderlying_snd : glueUnderlying h b m n e ≫ pre φ' j' =
    n ≫ strictExtensionForget (shrinkBoundary j' b) := (pushoutMapping_isPullback h φ').lift_snd ..

private def glueRelative : T ⟶ strictExtensionSpace b :=
  strictExtensionOfMap b (glueUnderlying h b m n e) (by
    rw [← pre_comp, ← Category.assoc, glueUnderlying_snd]
    exact strictExtension_pre (shrinkBoundary j' b) n) (by
    apply (pushoutMapping_isPullback h (p.obj ∘ φ')).hom_ext
    · rw [Category.assoc, ← pre_post i p φ', ← Category.assoc, glueUnderlying_fst, matched_target h b m n e]
      exact (constantMap_pre T b.lower b.lower_obj i).symm
    · rw [Category.assoc, ← pre_post j' p φ', ← Category.assoc, glueUnderlying_snd,
        strictExtension_post (shrinkBoundary j' b) n]
      exact (constantMap_pre T b.lower b.lower_obj j').symm)

private theorem glueRelative_fst : glueRelative h b m n e ≫ newCoordinate b = m := by
  rw [newCoordinate, ← Category.assoc, glueRelative, strictExtensionOfMap_forget, glueUnderlying_fst]

private theorem glueRelative_snd : glueRelative h b m n e ≫ stageRestriction j' b = n := by
  apply strictExtension_hom_ext
  rw [Category.assoc, stageRestriction_forget, ← Category.assoc, glueRelative, strictExtensionOfMap_forget,
    glueUnderlying_snd]

/-- The strict extension space of the actual enriched pushout is the pullback
of the mapping space of the new piece and the old strict extension space over
the original matching data. -/
theorem enrichedSuccessor_isPullback : IsPullback (newCoordinate b) (stageRestriction j' b)
    (enrichedComparison f p (φ' ∘ i.obj)) (enrichedMatchingData h b) := by
  refine IsPullback.of_isLimit' (enrichedSuccessor_commSq h b) (PullbackCone.IsLimit.mk _
    (fun s ↦ glueRelative h b s.fst s.snd s.condition) ?_ ?_ ?_)
  · intro s
    exact glueRelative_fst h b s.fst s.snd s.condition
  · intro s
    exact glueRelative_snd h b s.fst s.snd s.condition
  · intro s q h₁ h₂
    apply strictExtension_hom_ext
    rw [glueRelative, strictExtensionOfMap_forget]
    apply (pushoutMapping_isPullback h φ').hom_ext
    · rw [glueUnderlying_fst, Category.assoc]
      exact h₁
    · rw [glueUnderlying_snd, Category.assoc, ← stageRestriction_forget, ← Category.assoc, h₂]


end Matching

section Walking

open KanGeneratorSquare

variable {K L : SSet.{u}} (r : K ⟶ L) (p : C ⟶ D) (labels : asSCat L → C)

/-- The original target map on the hom between the attaching object labels. -/
abbrev cellHomMap : (labels .source ⟶[SSet] labels .target) ⟶
    (p.obj (labels .source) ⟶[SSet] p.obj (labels .target)) := p.map (labels .source) (labels .target)

/-- Evaluating a matching pair on the two forward homs gives a pullback square
with the actual Kan coefficient-space maps. -/
theorem walkingMatching_isPullback :
    IsPullback (pullback.fst (post (labels ∘ (walkingSimplicialArrow.map r).obj) p)
      (pre (p.obj ∘ labels) (walkingSimplicialArrow.map r)) ≫
        (walkingArrowIso (D := C) (labels ∘ (walkingSimplicialArrow.map r).obj)).hom)
      (pullback.snd (post (labels ∘ (walkingSimplicialArrow.map r).obj) p)
        (pre (p.obj ∘ labels) (walkingSimplicialArrow.map r)) ≫ (walkingArrowIso (D := D) (p.obj ∘ labels)).hom)
      ((ihom K).map (cellHomMap p labels)) ((MonoidalClosed.pre r).app _) := by
  refine (IsPullback.of_hasPullback (post (labels ∘ (walkingSimplicialArrow.map r).obj) p)
    (pre (p.obj ∘ labels) (walkingSimplicialArrow.map r))).of_iso (Iso.refl _)
    (walkingArrowIso (D := C) (labels ∘ (walkingSimplicialArrow.map r).obj))
    (walkingArrowIso (D := D) (p.obj ∘ labels))
    (walkingArrowIso (D := D) ((p.obj ∘ labels) ∘ (walkingSimplicialArrow.map r).obj)) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp]
  · exact walkingArrowIso_post (labels ∘ (walkingSimplicialArrow.map r).obj) p
  · exact walkingArrowIso_pre (p.obj ∘ labels) r

/-- The matching object for a walking-arrow map is isomorphic to the actual
Leibniz cotensor matching object, with both original coordinates. -/
@[expose] def walkingMatchingIso : enrichedMatching (walkingSimplicialArrow.map r) p labels ≅
    KanGeneratorSquare.matching r (cellHomMap p labels) := (walkingMatching_isPullback r p labels).isoPullback

@[reassoc (attr := simp)] theorem walkingMatchingIso_fst :
    (walkingMatchingIso r p labels).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫
      (walkingArrowIso (D := C) (labels ∘ (walkingSimplicialArrow.map r).obj)).hom :=
  (walkingMatching_isPullback r p labels).isoPullback_hom_fst

@[reassoc (attr := simp)] theorem walkingMatchingIso_snd :
    (walkingMatchingIso r p labels).hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫
      (walkingArrowIso (D := D) (p.obj ∘ labels)).hom :=
  (walkingMatching_isPullback r p labels).isoPullback_hom_snd

/-- Under forward-hom evaluation, the generic comparison is the actual
Leibniz cotensor comparison on the attaching hom. -/
theorem walkingComparison : enrichedComparison (walkingSimplicialArrow.map r) p labels ≫
    (walkingMatchingIso r p labels).hom = (walkingArrowIso labels).hom ≫
      KanGeneratorSquare.comparison r (cellHomMap p labels) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, walkingMatchingIso_fst, enrichedComparison_fst_assoc, comparison_fst]
    exact walkingArrowIso_pre labels r
  · simp only [Category.assoc, walkingMatchingIso_snd, enrichedComparison_snd_assoc, comparison_snd]
    exact walkingArrowIso_post labels p

variable {W R : SCat.{u}} {g : asSCat K ⟶ W} {i : asSCat L ⟶ P} {j' : W ⟶ P}
  {k' : R ⟶ W} {φ' : P → C} {p : C ⟶ D} {r : K ⟶ L}
  (h : IsPushout (walkingSimplicialArrow.map r) g i j') (b : RelativeBoundary (k' ≫ j') p φ')

/-- The actual matching map from the old extension space to the coefficient
matching object, using the original attaching labels. -/
@[expose] def walkingMatchingData : strictExtensionSpace (shrinkBoundary j' b) ⟶
    KanGeneratorSquare.matching r (cellHomMap p (φ' ∘ i.obj)) :=
  enrichedMatchingData h b ≫ (walkingMatchingIso r p (φ' ∘ i.obj)).hom

@[reassoc (attr := simp)] theorem walkingMatchingData_fst :
    walkingMatchingData h b ≫ pullback.fst _ _ = oldCoordinate h b ≫
      (walkingArrowIso (D := C) ((φ' ∘ i.obj) ∘ (walkingSimplicialArrow.map r).obj)).hom := by
  rw [walkingMatchingData, Category.assoc, walkingMatchingIso_fst, ← Category.assoc, enrichedMatchingData_fst]

@[reassoc (attr := simp)] theorem walkingMatchingData_snd :
    walkingMatchingData h b ≫ pullback.snd _ _ = lowerCoordinate b ≫
      (walkingArrowIso (D := D) (p.obj ∘ (φ' ∘ i.obj))).hom := by
  rw [walkingMatchingData, Category.assoc, walkingMatchingIso_snd, ← Category.assoc, enrichedMatchingData_snd]

/-- Read the new strict extension on the original forward hom of the attached
walking arrow. -/
abbrev walkingNewCoordinate (b : RelativeBoundary (k' ≫ j') p φ') : strictExtensionSpace b ⟶
    (ihom L).obj ((φ' (i.obj .source)) ⟶[SSet] (φ' (i.obj .target))) :=
  newCoordinate b ≫ (walkingArrowIso (D := C) (φ' ∘ i.obj)).hom

/-- The forward coordinate is evaluation on the original hom followed by
precomposition along the actual characteristic enriched functor. -/
theorem walkingNewCoordinate_onHom : walkingNewCoordinate (i := i) b =
    strictExtensionForget b ≫ onHom φ' (i.obj .source) (i.obj .target) ≫
      (MonoidalClosed.pre (i.map .source .target)).app _ := by
  rw [walkingNewCoordinate, newCoordinate, Category.assoc, walkingArrowIso_hom, pre_onHom]

/-- At an actual walking-arrow attachment the strict extension space is the
pullback of the original forward hom power and the old strict extension space
over the original Kan matching object. The two attaching labels may coincide;
no fibrancy or nonemptiness hypotheses are required. -/
theorem walkingSuccessor_isPullback : IsPullback (walkingNewCoordinate b) (stageRestriction j' b)
    (KanGeneratorSquare.comparison r (cellHomMap p (φ' ∘ i.obj))) (walkingMatchingData h b) := by
  refine (enrichedSuccessor_isPullback h b).of_iso (Iso.refl _)
    (walkingArrowIso (D := C) (φ' ∘ i.obj)) (Iso.refl _) (walkingMatchingIso r p (φ' ∘ i.obj)) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, walkingNewCoordinate]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · exact walkingComparison r p (φ' ∘ i.obj)
  · simp only [walkingMatchingData, Iso.refl_hom, Category.id_comp]

/-- The comparison to the actual coefficient pullback with the prescribed old
extension parameter space. -/
@[expose] def walkingSuccessorIso : strictExtensionSpace b ≅
    pullback (KanGeneratorSquare.comparison r (cellHomMap p (φ' ∘ i.obj))) (walkingMatchingData h b) :=
  (walkingSuccessor_isPullback h b).isoPullback

@[reassoc (attr := simp)] theorem walkingSuccessorIso_fst :
    (walkingSuccessorIso h b).hom ≫ pullback.fst _ _ = walkingNewCoordinate (i := i) b :=
  (walkingSuccessor_isPullback h b).isoPullback_hom_fst

@[reassoc (attr := simp)] theorem walkingSuccessorIso_snd :
    (walkingSuccessorIso h b).hom ≫ pullback.snd _ _ = stageRestriction j' b :=
  (walkingSuccessor_isPullback h b).isoPullback_hom_snd

end Walking

end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
