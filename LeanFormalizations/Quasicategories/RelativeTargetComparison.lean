module

public import LeanFormalizations.Quasicategories.RelativeCellPullback
public import LeanFormalizations.Quasicategories.KanCellSuccessor
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Target comparison of strict relative extension spaces

Postcomposition by the upper map of a commuting square of enriched target
functors compares the actual strict extension spaces. At a supplied walking-arrow
attachment this commutes with both projections of the coefficient pullback of
`RelativeCellPullback`. The actual Kan successor comparison therefore gives
the homotopy-invariance step in the corrected proof of HTT A.3.2.24, printed
p. 868, when its Kan-space hypotheses hold.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A B C D E : SCat.{u}}

/-- Postcompose the target of a fixed-object family, identifying its new labels
with the prescribed equal object function. -/
@[expose] def postTransport (a : C ⟶ D) (φ : A → C) (ψ : A → D) (h : a.obj ∘ φ = ψ) :
    space φ ⟶ space ψ := post φ a ≫ eqToHom (congrArg (space (C := A) (D := D)) h)

/-- Literal labels give the original postcomposition map. -/
theorem postTransport_rfl (a : C ⟶ D) (φ : A → C) : postTransport a φ (a.obj ∘ φ) rfl = post φ a := by
  simp only [postTransport, eqToHom_refl, Category.comp_id]

/-- The transported family is postcomposed with the actual powered-target functor. -/
theorem represent_postTransport (a : C ⟶ D) {φ : A → C} {ψ : A → D} (h : a.obj ∘ φ = ψ)
    {T : SSet.{u}} (m : T ⟶ space φ) :
    (represent ψ T (m ≫ postTransport a φ ψ h)).val = (represent φ T m).val.comp SSet (powerMap T a) := by
  subst ψ
  rw [postTransport_rfl]
  exact represent_post a m

/-- The actual maps of powered targets preserve composition. -/
theorem powerMap_comp (T : SSet.{u}) (a : C ⟶ D) (d : D ⟶ E) :
    powerMap T (a ≫ d) = (powerMap T a).comp SSet (powerMap T d) := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) ?_
  intro x y
  change (ihom T).map (a.map x y ≫ d.map (a.obj x) (a.obj y)) ≫ 𝟙 _ =
    (ihom T).map (a.map x y) ≫ (ihom T).map (d.map (a.obj x) (a.obj y))
  rw [Category.comp_id, Functor.map_comp]

/-- Postcomposition on the actual fixed-object spaces preserves composites. -/
theorem post_comp (a : C ⟶ D) (d : D ⟶ E) (φ : A → C) :
    post φ a ≫ post (a.obj ∘ φ) d = post φ (a ≫ d) := by
  apply represent_hom_ext
  have h₁ := represent_post d (post φ a)
  have h₂ := represent_post a (𝟙 (space φ))
  have h₃ := represent_post (a ≫ d) (𝟙 (space φ))
  rw [Category.id_comp] at h₂ h₃
  exact h₁.trans ((congrArg (fun q ↦ q.comp SSet (powerMap (space φ) d)) h₂).trans
    ((show ((represent φ (space φ) (𝟙 _)).val.comp SSet (powerMap (space φ) a)).comp SSet (powerMap (space φ) d) =
      (represent φ (space φ) (𝟙 _)).val.comp SSet (powerMap (space φ) (a ≫ d)) from by
        rw [powerMap_comp]
        exact Category.assoc (obj := SCat.{u}) _ _ _).trans h₃.symm))

/-- Equal target functors induce the same transported postcomposition map. -/
theorem postTransport_congr {a d : C ⟶ D} (e : a = d) {φ : A → C} {ψ : A → D}
    (ha : a.obj ∘ φ = ψ) (hd : d.obj ∘ φ = ψ) :
    postTransport a φ ψ ha = postTransport d φ ψ hd := by
  subst d
  rfl

/-- Postcomposition followed by transported postcomposition uses the original
composite target functor. -/
theorem postTransport_comp (a : C ⟶ D) (d : D ⟶ E) {φ : A → C} {χ : A → E}
    (h : d.obj ∘ (a.obj ∘ φ) = χ) : post φ a ≫ postTransport d (a.obj ∘ φ) χ h =
      postTransport (a ≫ d) φ χ h := by
  rw [postTransport, ← Category.assoc, post_comp]
  rfl

/-- A constant family remains the constant family of the actual composite. -/
theorem constantMap_postTransport (T : SSet.{u}) {φ : A → C} {ψ : A → D}
    (a : A ⟶ C) (ha : a.obj = φ) (d : C ⟶ D) (h : d.obj ∘ φ = ψ) :
    constantMap T a ha ≫ postTransport d φ ψ h = constantMap T (a ≫ d) ((congrArg (d.obj ∘ ·) ha).trans h) := by
  subst ψ
  rw [postTransport_rfl]
  exact constantMap_post T a ha d

private theorem constantMap_eq {a a' : A ⟶ C} (e : a = a') {φ : A → C}
    (ha : a.obj = φ) (ha' : a'.obj = φ) (T : SSet.{u}) : constantMap T a ha = constantMap T a' ha' := by
  subst a'
  rfl

/-- The strict extension space over the identity source is terminal when the
prescribed two functors already commute. This also supplies the initial stage
for induction on cell attachments. -/
def strictIdentityIsTerminal {p : C ⟶ D} {φ : A → C}
    (b : RelativeBoundary (𝟙 A) p φ) (h : b.old ≫ p = b.lower) : IsTerminal (strictExtensionSpace b) := by
  refine IsTerminal.ofUniqueHom (fun T ↦ strictExtensionOfMap b (constantMap T b.old b.old_obj)
    (by rw [pre_id, Category.comp_id]) (by
      rw [constantMap_post]
      exact constantMap_eq h _ _ _)) ?_
  intro T m
  apply strictExtension_hom_ext
  rw [strictExtensionOfMap_forget]
  have e := strictExtension_pre b m
  rw [pre_id, Category.comp_id] at e
  exact e

section Strict

variable {C' D' : SCat.{u}} {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p')

include w in
/-- The lower label after target comparison is the originally prescribed
label, transported along the actual commuting square. -/
theorem targetLabel_eq (φ : A → C) : v₀.obj ∘ (p.obj ∘ φ) = p'.obj ∘ (u₀.obj ∘ φ) :=
  congrArg (fun q : C ⟶ D' ↦ q.obj ∘ φ) w.w

include w in
/-- The original two paths of target postcomposition agree with the indicated
transport of the lower labels. -/
theorem postTarget_square (φ : A → C) :
    post φ u₀ ≫ post (u₀.obj ∘ φ) p' = post φ p ≫ postTransport v₀ (p.obj ∘ φ)
      (p'.obj ∘ (u₀.obj ∘ φ)) (targetLabel_eq w φ) := by
  rw [post_comp, postTransport_comp]
  exact (postTransport_rfl (u₀ ≫ p') φ).symm.trans (postTransport_congr w.w.symm rfl (targetLabel_eq w φ))

/-- The actual prescribed boundary after the agreeing target functors are
postcomposed on its two legs. -/
@[expose] def targetBoundary {k : A ⟶ B} {φ : B → C} (b : RelativeBoundary k p φ) :
    RelativeBoundary k p' (u₀.obj ∘ φ) where
  old := b.old.comp SSet u₀
  lower := b.lower.comp SSet v₀
  old_obj := congrArg (u₀.obj ∘ ·) b.old_obj
  lower_obj := by
    change v₀.obj ∘ b.lower.obj = _
    exact (congrArg (v₀.obj ∘ ·) b.lower_obj).trans (targetLabel_eq w φ)

variable {k : A ⟶ B} {φ : B → C} (b : RelativeBoundary k p φ)
  (b' : RelativeBoundary k p' (u₀.obj ∘ φ))
  (ho : b'.old = b.old ≫ u₀) (hl : b'.lower = b.lower ≫ v₀)

/-- The actual change of a strict extension under postcomposition, using the
prescribed equal composites for the old and lower functors. -/
@[expose] def strictTargetMap : strictExtensionSpace b ⟶ strictExtensionSpace b' :=
  strictExtensionOfMap b' (strictExtensionForget b ≫ post φ u₀) (by
    rw [Category.assoc, ← pre_post, ← Category.assoc]
    have e := strictExtension_pre b (𝟙 (strictExtensionSpace b))
    rw [Category.id_comp] at e
    rw [e, constantMap_post]
    exact constantMap_eq ho.symm _ _ _) (by
    rw [Category.assoc, postTarget_square w, ← Category.assoc]
    have e := strictExtension_post b (𝟙 (strictExtensionSpace b))
    rw [Category.id_comp] at e
    rw [e, constantMap_postTransport]
    exact constantMap_eq hl.symm _ _ _)

@[reassoc (attr := simp)] theorem strictTargetMap_forget :
    strictTargetMap w b b' ho hl ≫ strictExtensionForget b' = strictExtensionForget b ≫ post φ u₀ :=
  strictExtensionOfMap_forget ..

/-- The actual relative family is postcomposed by the original powered map. -/
theorem strictTargetMap_family {T : SSet.{u}} (m : T ⟶ strictExtensionSpace b) :
    (strictExtensionEquiv b' T (m ≫ strictTargetMap w b b' ho hl)).val.val =
      (strictExtensionEquiv b T m).val.val.comp SSet (powerMap T u₀) := by
  rw [strictExtensionEquiv_forget, strictExtensionEquiv_forget, Category.assoc,
    strictTargetMap_forget, ← Category.assoc, represent_post]

end Strict

section Stage

variable {P C' D' : SCat.{u}} {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p') {k : A ⟶ B} (j : B ⟶ P) {φ : P → C}
  (b : RelativeBoundary (k ≫ j) p φ) (b' : RelativeBoundary (k ≫ j) p' (u₀.obj ∘ φ))
  (ho : b'.old = b.old ≫ u₀) (hl : b'.lower = b.lower ≫ v₀)

/-- The same target comparison on the old-stage strict boundaries. Their
prescribed lower functors are the actual restrictions of the global ones. -/
@[expose] def stageTargetMap : strictExtensionSpace (shrinkBoundary j b) ⟶
    strictExtensionSpace (shrinkBoundary j b') :=
  strictTargetMap w (shrinkBoundary j b) (shrinkBoundary j b') ho (by
    change j ≫ b'.lower = (j ≫ b.lower) ≫ v₀
    rw [hl, Category.assoc])

@[reassoc (attr := simp)] theorem stageTargetMap_forget :
    stageTargetMap w j b b' ho hl ≫ strictExtensionForget (shrinkBoundary j b') =
      strictExtensionForget (shrinkBoundary j b) ≫ post (φ ∘ j.obj) u₀ :=
  strictTargetMap_forget ..

/-- The actual old-stage source restriction commutes with target comparison. -/
theorem stageRestriction_targetMap : strictTargetMap w b b' ho hl ≫ stageRestriction j b' =
    stageRestriction j b ≫ stageTargetMap w j b b' ho hl := by
  apply strictExtension_hom_ext
  simp only [Category.assoc, stageRestriction_forget, stageTargetMap_forget,
    strictTargetMap_forget_assoc, stageRestriction_forget_assoc]
  rw [pre_post]

end Stage

section HomComparison

variable {C' D' : SCat.{u}} {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p')

include w in
/-- The actual object equality supplied by the commuting enriched square. -/
theorem targetObject_eq (x : C) : v₀.obj (p.obj x) = p'.obj (u₀.obj x) :=
  congrArg (fun q : C ⟶ D' ↦ q.obj x) w.w

/-- The lower hom map of the target comparison, with both endpoint objects
identified by the original commuting square. -/
@[expose] def targetHomMap (x y : C) : (p.obj x ⟶[SSet] p.obj y) ⟶
    (p'.obj (u₀.obj x) ⟶[SSet] p'.obj (u₀.obj y)) :=
  homMap v₀ (targetObject_eq w x) (targetObject_eq w y)

/-- The actual hom square inherited from the commuting enriched square. -/
theorem targetHomSquare (x y : C) : CommSq (p.map x y) (u₀.map x y)
    (targetHomMap w x y) (p'.map (u₀.obj x) (u₀.obj y)) := by
  constructor
  have h := homMap_comp (F := p) (G := v₀) (H := u₀ ≫ p') w.w
    (a := x) (b := y) rfl rfl (targetObject_eq w x) (targetObject_eq w y) rfl rfl
  have h' := homMap_comp (F := u₀) (G := p') (H := u₀ ≫ p') rfl
    (a := x) (b := y) rfl rfl rfl rfl rfl rfl
  simp only [homMap, eqToHom_refl, Category.comp_id] at h'
  change p.map x y ≫ (v₀.map (p.obj x) (p.obj y) ≫ eqToHom _) = _
  change (p.map x y ≫ 𝟙 _) ≫ _ = _ at h
  rw [Category.comp_id] at h
  exact h.trans h'.symm

end HomComparison

/-- Forward-hom evaluation under transported postcomposition is the original
hom map with the prescribed endpoint identifications. -/
theorem walkingArrowIso_postTransport {L : SSet.{u}} (a : C ⟶ D)
    {labels : asSCat L → C} {labels' : asSCat L → D} (h : a.obj ∘ labels = labels') :
    postTransport a labels labels' h ≫ (walkingArrowIso labels').hom = (walkingArrowIso labels).hom ≫
      (ihom L).map (homMap a (congrFun h .source) (congrFun h .target)) := by
  subst labels'
  rw [postTransport_rfl]
  simp only [homMap, eqToHom_refl, Category.comp_id]
  exact walkingArrowIso_post labels a

section CellComparison

variable {U V W R P C' D' : SCat.{u}} {f : U ⟶ V} {g : U ⟶ W} {i : V ⟶ P} {j : W ⟶ P}
  {k : R ⟶ W} {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p') (h : IsPushout f g i j) {φ : P → C}
  (b : RelativeBoundary (k ≫ j) p φ) (b' : RelativeBoundary (k ≫ j) p' (u₀.obj ∘ φ))
  (ho : b'.old = b.old ≫ u₀) (hl : b'.lower = b.lower ≫ v₀)

/-- The old attaching family is changed by the actual upper target map. -/
theorem oldCoordinate_target : stageTargetMap w j b b' ho hl ≫ oldCoordinate h b' =
    oldCoordinate h b ≫ post ((φ ∘ i.obj) ∘ f.obj) u₀ := by
  simp only [oldCoordinate, Category.assoc, stageTargetMap_forget_assoc]
  exact congrArg (strictExtensionForget (shrinkBoundary j b) ≫ ·)
    (restriction_post g u₀ (congrArg (fun q : U ⟶ P ↦ φ ∘ q.obj) h.w.symm)).symm

/-- The lower prescription is transported by the actual lower target map,
including the endpoint identifications of the commuting square. -/
theorem lowerCoordinate_target : stageTargetMap w j b b' ho hl ≫ lowerCoordinate (i := i) b' =
    lowerCoordinate (i := i) b ≫ postTransport v₀ (p.obj ∘ (φ ∘ i.obj))
      (p'.obj ∘ ((u₀.obj ∘ φ) ∘ i.obj)) (targetLabel_eq w (φ ∘ i.obj)) := by
  simp only [lowerCoordinate, constantMap_natural, constantMap_postTransport]
  apply constantMap_eq
  change i ≫ b'.lower = (i ≫ b.lower) ≫ v₀
  rw [hl, Category.assoc]

/-- The new-piece family is changed by the actual upper target map. -/
theorem newCoordinate_target : strictTargetMap w b b' ho hl ≫ newCoordinate (i := i) b' =
    newCoordinate (i := i) b ≫ post (φ ∘ i.obj) u₀ := by
  simp only [newCoordinate, Category.assoc, strictTargetMap_forget_assoc]
  rw [pre_post]

end CellComparison

section KanStage

variable {K L : SSet.{u}} {W R P : SCat.{u}} {r : K ⟶ L}
  {g : asSCat K ⟶ W} {i : asSCat L ⟶ P} {j : W ⟶ P} {k : R ⟶ W}
  {p : C ⟶ D} {φ : P → C} (h : IsPushout (walkingSimplicialArrow.map r) g i j)
  (b : RelativeBoundary (k ≫ j) p φ)

include h in
/-- The original enriched stage restriction is a Kan fibration when the
attaching hom is mono and the local target hom map is a Kan fibration. -/
theorem walkingStage_fibration [Mono r] [Fibration (cellHomMap p (φ ∘ i.obj))] :
    Fibration (stageRestriction j b) := by
  let _ := KanCellSuccessor.projection_fibration r (cellHomMap p (φ ∘ i.obj)) (walkingMatchingData h b)
  rw [← walkingSuccessorIso_snd h b]
  infer_instance

include h in
/-- A Kan old strict extension space gives a Kan new strict extension space. -/
theorem walkingStage_kan [Mono r] [Fibration (cellHomMap p (φ ∘ i.obj))]
    [(strictExtensionSpace (shrinkBoundary j b)).KanComplex] : (strictExtensionSpace b).KanComplex := by
  let _ := walkingStage_fibration h b
  exact isFibrant_of_fibration (stageRestriction j b)

end KanStage

section Walking

open KanGeneratorSquare

variable {K L : SSet.{u}} {W R P C' D' : SCat.{u}} {r : K ⟶ L}
  {g : asSCat K ⟶ W} {i : asSCat L ⟶ P} {j : W ⟶ P} {k : R ⟶ W}
  {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p') (h : IsPushout (walkingSimplicialArrow.map r) g i j) {φ : P → C}
  (b : RelativeBoundary (k ≫ j) p φ) (b' : RelativeBoundary (k ≫ j) p' (u₀.obj ∘ φ))
  (ho : b'.old = b.old ≫ u₀) (hl : b'.lower = b.lower ≫ v₀)

local notation "x₀" => φ (i.obj SimplicialWalkingArrow.source)
local notation "y₀" => φ (i.obj SimplicialWalkingArrow.target)

/-- The actual new-cell coordinate is postcomposed on the original attaching hom. -/
theorem walkingNewCoordinate_target : strictTargetMap w b b' ho hl ≫ walkingNewCoordinate (i := i) b' =
    walkingNewCoordinate (i := i) b ≫ (ihom L).map (u₀.map x₀ y₀) := by
  let e := walkingArrowIso (D := C) (φ ∘ i.obj)
  let e' := walkingArrowIso (D := C') ((u₀.obj ∘ φ) ∘ i.obj)
  change strictTargetMap w b b' ho hl ≫ (newCoordinate (i := i) b' ≫ e'.hom) =
    (newCoordinate (i := i) b ≫ e.hom) ≫ (ihom L).map (u₀.map x₀ y₀)
  calc
    _ = (strictTargetMap w b b' ho hl ≫ newCoordinate (i := i) b') ≫ e'.hom := (Category.assoc ..).symm
    _ = (newCoordinate (i := i) b ≫ post (φ ∘ i.obj) u₀) ≫ e'.hom :=
      congrArg (· ≫ e'.hom) (newCoordinate_target (i := i) w b b' ho hl)
    _ = newCoordinate (i := i) b ≫ (post (φ ∘ i.obj) u₀ ≫ e'.hom) := Category.assoc ..
    _ = newCoordinate (i := i) b ≫ (e.hom ≫ (ihom L).map (u₀.map x₀ y₀)) :=
      congrArg (newCoordinate (i := i) b ≫ ·) (walkingArrowIso_post (φ ∘ i.obj) u₀)
    _ = _ := (Category.assoc ..).symm

/-- Both original matching coordinates commute with the old strict-extension
map and the actual maps of the attaching homs. -/
theorem walkingMatchingData_target : walkingMatchingData h b ≫ vertical r (targetHomSquare w x₀ y₀) =
    stageTargetMap w j b b' ho hl ≫ walkingMatchingData h b' := by
  let a := walkingMatchingData h b
  let a' := walkingMatchingData h b'
  let c := vertical r (targetHomSquare w x₀ y₀)
  let t := stageTargetMap w j b b' ho hl
  let f₁ := pullback.fst ((ihom K).map (cellHomMap p (φ ∘ i.obj)))
    ((MonoidalClosed.pre r).app _)
  let f₁' := pullback.fst ((ihom K).map (cellHomMap p' ((u₀.obj ∘ φ) ∘ i.obj)))
    ((MonoidalClosed.pre r).app _)
  let f₂ := pullback.snd ((ihom K).map (cellHomMap p (φ ∘ i.obj)))
    ((MonoidalClosed.pre r).app _)
  let f₂' := pullback.snd ((ihom K).map (cellHomMap p' ((u₀.obj ∘ φ) ∘ i.obj)))
    ((MonoidalClosed.pre r).app _)
  apply pullback.hom_ext
  · let o := oldCoordinate h b
    let o' := oldCoordinate h b'
    let e := walkingArrowIso (D := C) ((φ ∘ i.obj) ∘ (walkingSimplicialArrow.map r).obj)
    let e' := walkingArrowIso (D := C') (((u₀.obj ∘ φ) ∘ i.obj) ∘ (walkingSimplicialArrow.map r).obj)
    let up := (ihom K).map (u₀.map x₀ y₀)
    let po := post ((φ ∘ i.obj) ∘ (walkingSimplicialArrow.map r).obj) u₀
    have hc : c ≫ f₁' = f₁ ≫ up := vertical_fst r (targetHomSquare w x₀ y₀)
    have ha : a ≫ f₁ = o ≫ e.hom := walkingMatchingData_fst h b
    have ha' : a' ≫ f₁' = o' ≫ e'.hom := walkingMatchingData_fst h b'
    have ht : t ≫ o' = o ≫ po := oldCoordinate_target w h b b' ho hl
    have he : po ≫ e'.hom = e.hom ≫ up :=
      walkingArrowIso_post ((φ ∘ i.obj) ∘ (walkingSimplicialArrow.map r).obj) u₀
    change (a ≫ c) ≫ f₁' = (t ≫ a') ≫ f₁'
    calc
      _ = a ≫ (c ≫ f₁') := Category.assoc ..
      _ = a ≫ (f₁ ≫ up) := congrArg (a ≫ ·) hc
      _ = (a ≫ f₁) ≫ up := (Category.assoc ..).symm
      _ = (o ≫ e.hom) ≫ up := congrArg (· ≫ up) ha
      _ = o ≫ (e.hom ≫ up) := Category.assoc ..
      _ = o ≫ (po ≫ e'.hom) := congrArg (o ≫ ·) he.symm
      _ = (o ≫ po) ≫ e'.hom := (Category.assoc ..).symm
      _ = (t ≫ o') ≫ e'.hom := congrArg (· ≫ e'.hom) ht.symm
      _ = t ≫ (o' ≫ e'.hom) := Category.assoc ..
      _ = t ≫ (a' ≫ f₁') := congrArg (t ≫ ·) ha'.symm
      _ = _ := (Category.assoc ..).symm
  · let o := lowerCoordinate (i := i) b
    let o' := lowerCoordinate (i := i) b'
    let e := walkingArrowIso (D := D) (p.obj ∘ (φ ∘ i.obj))
    let e' := walkingArrowIso (D := D') (p'.obj ∘ ((u₀.obj ∘ φ) ∘ i.obj))
    let up := (ihom L).map (targetHomMap w x₀ y₀)
    let po := postTransport v₀ (p.obj ∘ (φ ∘ i.obj)) (p'.obj ∘ ((u₀.obj ∘ φ) ∘ i.obj))
      (targetLabel_eq w (φ ∘ i.obj))
    have hc : c ≫ f₂' = f₂ ≫ up := vertical_snd r (targetHomSquare w x₀ y₀)
    have ha : a ≫ f₂ = o ≫ e.hom := walkingMatchingData_snd h b
    have ha' : a' ≫ f₂' = o' ≫ e'.hom := walkingMatchingData_snd h b'
    have ht : t ≫ o' = o ≫ po := lowerCoordinate_target (i := i) w b b' ho hl
    have he : po ≫ e'.hom = e.hom ≫ up :=
      walkingArrowIso_postTransport v₀ (targetLabel_eq w (φ ∘ i.obj))
    change (a ≫ c) ≫ f₂' = (t ≫ a') ≫ f₂'
    calc
      _ = a ≫ (c ≫ f₂') := Category.assoc ..
      _ = a ≫ (f₂ ≫ up) := congrArg (a ≫ ·) hc
      _ = (a ≫ f₂) ≫ up := (Category.assoc ..).symm
      _ = (o ≫ e.hom) ≫ up := congrArg (· ≫ up) ha
      _ = o ≫ (e.hom ≫ up) := Category.assoc ..
      _ = o ≫ (po ≫ e'.hom) := congrArg (o ≫ ·) he.symm
      _ = (o ≫ po) ≫ e'.hom := (Category.assoc ..).symm
      _ = (t ≫ o') ≫ e'.hom := congrArg (· ≫ e'.hom) ht.symm
      _ = t ≫ (o' ≫ e'.hom) := Category.assoc ..
      _ = t ≫ (a' ≫ f₂') := congrArg (t ≫ ·) ha'.symm
      _ = _ := (Category.assoc ..).symm

/-- The original coefficient successor map formed with the two actual old-stage
matching maps and the comparison of the original attaching homs. -/
abbrev walkingCoefficientMap :
    KanCellSuccessor.space r (cellHomMap p (φ ∘ i.obj)) (walkingMatchingData h b) ⟶
      KanCellSuccessor.space r (cellHomMap p' ((u₀.obj ∘ φ) ∘ i.obj)) (walkingMatchingData h b') :=
  KanCellSuccessor.map r (cellHomMap p (φ ∘ i.obj)) (walkingMatchingData h b) (targetHomSquare w x₀ y₀)
    (walkingMatchingData h b') (stageTargetMap w j b b' ho hl) (walkingMatchingData_target w h b b' ho hl)

/-- The actual strict target map intertwines the original enriched successor
isomorphisms with the actual comparison of coefficient-space pullbacks. -/
theorem walkingSuccessorIso_target :
    strictTargetMap w b b' ho hl ≫ (walkingSuccessorIso h b').hom =
      (walkingSuccessorIso h b).hom ≫ walkingCoefficientMap w h b b' ho hl := by
  let c := walkingCoefficientMap w h b b' ho hl
  let t := strictTargetMap w b b' ho hl
  let e := walkingSuccessorIso h b
  let e' := walkingSuccessorIso h b'
  let f₁ := pullback.fst (comparison r (cellHomMap p (φ ∘ i.obj))) (walkingMatchingData h b)
  let f₁' := pullback.fst (comparison r (cellHomMap p' ((u₀.obj ∘ φ) ∘ i.obj))) (walkingMatchingData h b')
  let f₂ := pullback.snd (comparison r (cellHomMap p (φ ∘ i.obj))) (walkingMatchingData h b)
  let f₂' := pullback.snd (comparison r (cellHomMap p' ((u₀.obj ∘ φ) ∘ i.obj))) (walkingMatchingData h b')
  apply pullback.hom_ext
  · let up := (ihom L).map (u₀.map x₀ y₀)
    let n := walkingNewCoordinate (i := i) b
    let n' := walkingNewCoordinate (i := i) b'
    have hc : c ≫ f₁' = f₁ ≫ up := KanCellSuccessor.map_fst ..
    have he : e.hom ≫ f₁ = n := walkingSuccessorIso_fst h b
    have he' : e'.hom ≫ f₁' = n' := walkingSuccessorIso_fst h b'
    have ht : t ≫ n' = n ≫ up := walkingNewCoordinate_target (i := i) w b b' ho hl
    change (t ≫ e'.hom) ≫ f₁' = (e.hom ≫ c) ≫ f₁'
    calc
      _ = t ≫ (e'.hom ≫ f₁') := Category.assoc ..
      _ = t ≫ n' := congrArg (t ≫ ·) he'
      _ = n ≫ up := ht
      _ = (e.hom ≫ f₁) ≫ up := congrArg (· ≫ up) he.symm
      _ = e.hom ≫ (f₁ ≫ up) := Category.assoc ..
      _ = e.hom ≫ (c ≫ f₁') := congrArg (e.hom ≫ ·) hc.symm
      _ = _ := (Category.assoc ..).symm
  · let up := stageTargetMap w j b b' ho hl
    let n := stageRestriction j b
    let n' := stageRestriction j b'
    have hc : c ≫ f₂' = f₂ ≫ up := KanCellSuccessor.map_snd ..
    have he : e.hom ≫ f₂ = n := walkingSuccessorIso_snd h b
    have he' : e'.hom ≫ f₂' = n' := walkingSuccessorIso_snd h b'
    have ht : t ≫ n' = n ≫ up := stageRestriction_targetMap w j b b' ho hl
    change (t ≫ e'.hom) ≫ f₂' = (e.hom ≫ c) ≫ f₂'
    calc
      _ = t ≫ (e'.hom ≫ f₂') := Category.assoc ..
      _ = t ≫ n' := congrArg (t ≫ ·) he'
      _ = n ≫ up := ht
      _ = (e.hom ≫ f₂) ≫ up := congrArg (· ≫ up) he.symm
      _ = e.hom ≫ (f₂ ≫ up) := Category.assoc ..
      _ = e.hom ≫ (c ≫ f₂') := congrArg (e.hom ≫ ·) hc.symm
      _ = _ := (Category.assoc ..).symm

include h in
/-- Under the given Kan coefficient and old-extension hypotheses, the actual
strict enriched target comparison at the successor has a simplicial homotopy
inverse. No fibration condition is imposed on either comparing hom map or on
the old-extension comparison. -/
theorem walkingTarget_inverse [Mono r]
    [Fibration (cellHomMap p (φ ∘ i.obj))] [Fibration (cellHomMap p' ((u₀.obj ∘ φ) ∘ i.obj))]
    [(x₀ ⟶[SSet] y₀).KanComplex] [(p.obj x₀ ⟶[SSet] p.obj y₀).KanComplex]
    [(u₀.obj x₀ ⟶[SSet] u₀.obj y₀).KanComplex]
    [(p'.obj (u₀.obj x₀) ⟶[SSet] p'.obj (u₀.obj y₀)).KanComplex]
    [(strictExtensionSpace (shrinkBoundary j b)).KanComplex]
    [(strictExtensionSpace (shrinkBoundary j b')).KanComplex]
    (hk : HasSimplicialHomotopyInverse (stageTargetMap w j b b' ho hl))
    (hu : HasSimplicialHomotopyInverse (u₀.map x₀ y₀))
    (hv : HasSimplicialHomotopyInverse (targetHomMap w x₀ y₀)) :
    HasSimplicialHomotopyInverse (strictTargetMap w b b' ho hl) := by
  let _ := walkingStage_kan h b
  let _ := walkingStage_kan h b'
  let _ := KanCellSuccessor.space_kan r (cellHomMap p (φ ∘ i.obj)) (walkingMatchingData h b)
  let _ := KanCellSuccessor.space_kan r (cellHomMap p' ((u₀.obj ∘ φ) ∘ i.obj)) (walkingMatchingData h b')
  let e := walkingSuccessorIso h b
  let e' := walkingSuccessorIso h b'
  let c := walkingCoefficientMap w h b b' ho hl
  let t := strictTargetMap w b b' ho hl
  let _ : Fibration (p'.map (u₀.obj x₀) (u₀.obj y₀)) :=
    inferInstanceAs (Fibration (cellHomMap p' ((u₀.obj ∘ φ) ∘ i.obj)))
  let _ : ((φ ∘ i.obj) .source ⟶[SSet] (φ ∘ i.obj) .target).KanComplex :=
    inferInstanceAs ((x₀ ⟶[SSet] y₀).KanComplex)
  let _ : (p.obj ((φ ∘ i.obj) .source) ⟶[SSet] p.obj ((φ ∘ i.obj) .target)).KanComplex :=
    inferInstanceAs ((p.obj x₀ ⟶[SSet] p.obj y₀).KanComplex)
  have hc : HasSimplicialHomotopyInverse c := KanCellSuccessor.map_inverse r
    (cellHomMap p (φ ∘ i.obj)) (walkingMatchingData h b) (targetHomSquare w x₀ y₀)
    (walkingMatchingData h b') (stageTargetMap w j b b' ho hl) (walkingMatchingData_target w h b b' ho hl) hk hu hv
  have he : t ≫ e'.hom = e.hom ≫ c := walkingSuccessorIso_target w h b b' ho hl
  have he' : c ≫ e'.inv = e.inv ≫ t := by
    apply (cancel_epi e.hom).1
    calc
      _ = (e.hom ≫ c) ≫ e'.inv := (Category.assoc ..).symm
      _ = (t ≫ e'.hom) ≫ e'.inv := congrArg (· ≫ e'.inv) he.symm
      _ = t := by rw [Category.assoc, e'.hom_inv_id, Category.comp_id]
      _ = (𝟙 _) ≫ t := (Category.id_comp _).symm
      _ = (e.hom ≫ e.inv) ≫ t := congrArg (· ≫ t) e.hom_inv_id.symm
      _ = _ := Category.assoc ..
  exact hasSimplicialHomotopyInverse_of_iso_square c t e.inv e'.inv he' hc

end Walking

end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
