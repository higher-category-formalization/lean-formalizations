module

public import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
public import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import LeanFormalizations.Quasicategories.TriangleSectionFamilies
public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
public import LeanFormalizations.Quasicategories.FixedEdgeKanCriterion
import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
# Yoneda transport on the whole family of arrows

The two uses of function extensionality in Rzk sHoTT, §9, Lemma 9.2(ii),
depend on the variable target and the variable arrow. Here the comparison lives on
the actual prism over the point undercategory. Restricting at the target gives a path
of sections over the base, uniformly in the input. We normalize transport on the identity
by a relative lift. This makes the path stationary under evaluation there.

The path is prescribed by the target contraction evaluated on the postcomposed
family, then projected at 1. This models the witness of §8.17 before projecting as
in `is-natural-in-family-yon` in `09-yoneda.rzk.md`. The analytic comparison assumes
strict simplicial representatives. It does not interpret the Rzk syntax.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.YonedaTransport

open SSet

noncomputable section

variable {C X X' : SSet.{u}} (p : X ⟶ C) (q : X' ⟶ C) (x : C _⦋0⦌)

/-- The join model of the point undercategory. -/
abbrev shape := joinExtensions (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)

/-- The actual identity vertex, used also by point evaluation. -/
abbrev tip := (SSet.const (pointUndercategoryIdentity x) : (Δ[0] : SSet.{u}) ⟶ shape x)

/-- The projection recording the varying target. -/
abbrev target := joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)

/-- Strict vertex fiber over the source. -/
abbrev fiber := pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)

/-- The specified arrow to each object, simultaneously on every simplex of the slice. -/
def prism : (Δ[1] : SSet.{u}) ⊗ shape x ⟶ C :=
  (fixedSourceArrowsHomEquiv x (pointUndercategoryToFixedSourceArrows x)).val

theorem prism_source : leftCylinderEndpoint 0 (shape x) ≫ prism x = SSet.const x :=
  (fixedSourceArrowsHomEquiv x (pointUndercategoryToFixedSourceArrows x)).property

theorem prism_target : leftCylinderEndpoint 1 (shape x) ≫ prism x = target x := by
  rw [prism, fixedSourceArrowsHomEquiv_target, pointUndercategoryToFixedSourceArrows_target]

theorem prism_identity : (Δ[1] : SSet.{u}) ◁ tip x ≫ prism x = SSet.const x := by
  rw [prism, ← fixedSourceArrowsHomEquiv_naturality,
    pointUndercategoryToFixedSourceArrows_computation]
  -- The constant edge under x corresponds to the constant joined map in the adjunction.
  let a := ((simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv (Δ[0] : SSet.{u})
    (Under.mk (SSet.const x))).symm (tip x)
  have h := simplicialJoinUnderLeft_homEquiv_app_right a (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)
  rw [show SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) = 𝟙 (Δ[0] : SSet.{u}) from
    stdSimplex.isTerminalObj₀.hom_ext _ _,
    show Prod.mkHom (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) =
      𝟙 ((Δ[0] : SSet.{u}), (Δ[0] : SSet.{u})) from rfl, simplicialJoinBifunctor.map_id] at h
  erw [Category.id_comp] at h
  dsimp only [a] at h
  erw [Equiv.apply_symm_apply] at h
  change ((SSet.yonedaEquiv (tip x)).right) = _ at h
  rw [tip, SSet.yonedaEquiv_const] at h
  rw [← h]
  change cylinderToPrefixPointJoin 0 ≫ SSet.const x = _
  rw [SSet.comp_const]

/-- The source face together with the cylinder on the identity arrow. -/
@[expose] def boundary :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet)
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (tip x)

private theorem anodyne : leftAnodyneExtensions (boundary x).ι := by
  let : Mono (tip x) := stdSimplex.isTerminalObj₀.mono_from _
  let R := (boundary x).flipTensor
  have h : leftAnodyneExtensions R.ι :=
    leftAnodyneExtensions_cartesianPushoutProduct leftAnodyneExtensions_initialEndpoint R
  exact (leftFibrations.llp.arrow_mk_iso_iff
    (show Arrow.mk (boundary x).ι ≅ Arrow.mk R.ι from Arrow.isoMk (Iso.refl _) (β_ _ _))).2 h

private abbrev zero : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

/-- The source of the interval times the whole indexing shape. -/
abbrev zeroFace := (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ shape x

/-- The entire family at the terminal vertex. -/
abbrev lastFace := leftCylinderEndpoint 1 (shape x)

private theorem initial_face : zeroFace x ≫ prism x = SSet.const x := by
  rw [zeroFace, stdSimplex.δ_one_eq_const]
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ shape x =
      snd _ _ ≫ leftCylinderEndpoint 0 (shape x) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  rw [h, Category.assoc, prism_source, SSet.comp_const]

private theorem glue_left : (boundary x).inl ≫ (boundary x).ι = (Δ[1] : SSet.{u}) ◁ tip x :=
  (boundary x).inl_ι
private theorem glue_right : (boundary x).inr ≫ (boundary x).ι = zeroFace x := (boundary x).inr_ι

/-- The base diagram is constant on the glued domain. -/
theorem onBoundary : (boundary x).ι ≫ prism x = SSet.const x := by
  apply (boundary x).isPushout.hom_ext
  · rw [← Category.assoc, glue_left, prism_identity, SSet.comp_const]
  · rw [← Category.assoc, glue_right, initial_face, SSet.comp_const]

private theorem source_rlp (hp : leftFibrations p) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction (boundary x).ι p (prism x)) := by
  let i := (boundary x).ι
  have : Mono i := by
    let : Mono (tip x) := stdSimplex.isTerminalObj₀.mono_from _
    have : Mono (Arrow.mk zero.{u}).hom := stdSimplex.isTerminalObj₀.mono_from _
    have : Mono (Arrow.mk (tip x)).hom := stdSimplex.isTerminalObj₀.mono_from _
    exact inferInstanceAs (Mono (Arrow.mk zero.{u} □ Arrow.mk (tip x)).hom)
  let Q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  exact (rlp_monomorphisms_internalHomComparison_iff_sectionSpaceRestriction i p hp Q).mp
    (rlp_monomorphisms_internalHomComparison_of_leftAnodyne (anodyne x) hp Q) _

/-- Constant value of the input on the initial face and the whole identity cylinder. -/
@[expose] def input : fiber p x ⟶ sectionSpace p ((boundary x).ι ≫ prism x) :=
  (sectionSpaceHomEquiv p _ _).symm
    ⟨snd _ _ ≫ pullback.fst p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C), by
      rw [Category.assoc, pullback.condition, onBoundary, SSet.comp_const,
        SSet.comp_const, SSet.comp_const]⟩

/-- Restrict a family of dependent lifts to its two prescribed pieces. -/
@[expose] def restrict := sectionSpaceRestriction (boundary x).ι p (prism x)

/-- Every parameterized input has a normalized family of transports. -/
theorem exists_center (hp : leftFibrations p) :
    ∃ s : fiber p x ⟶ sectionSpace p (prism x), s ≫ restrict p x = input p x := by
  obtain ⟨s, _, h, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms (source_rlp p x hp)
  refine ⟨input p x ≫ s, ?_⟩
  rw [Category.assoc, show s ≫ restrict p x = _ from h, Category.comp_id]

/-- Restriction with the composite base diagram identified with the specified one. -/
@[expose] def restrictAt {A B : SSet.{u}} (i : A ⟶ B) (g : B ⟶ C)
    (a : A ⟶ C) (h : i ≫ g = a) : sectionSpace p g ⟶ sectionSpace p a := by
  subst a
  exact sectionSpaceRestriction i p g

private theorem restrictAt_family {A B K : SSet.{u}} (i : A ⟶ B) (g : B ⟶ C)
    (a : A ⟶ C) (h : i ≫ g = a) (s : K ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p a K (s ≫ restrictAt p i g a h)).val =
      i ▷ K ≫ (sectionSpaceHomEquiv p g K s).val := by
  subst a
  exact sectionSpaceHomEquiv_comp_restriction p g i s

/-- Last-vertex projection of an entire family of dependent arrows. -/
@[expose] def project : sectionSpace p (prism x) ⟶ sectionSpace p (target x) :=
  restrictAt p (lastFace x) (prism x) (target x) (prism_target x)

/-- Restrict a normalized family with an arbitrary parameter. The first equation
specifies the input for every arrow, the second fixes the whole identity lift, and
the last computes the family used as the value of the Yoneda map. -/
theorem project_family {K : SSet.{u}} (a : K ⟶ fiber p x)
    (s : K ⟶ sectionSpace p (prism x)) (hs : s ≫ restrict p x = a ≫ input p x) :
    let h := (sectionSpaceHomEquiv p (prism x) K s).val
    let v := pullback.fst p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    (zeroFace x ▷ K) ≫ h = snd _ K ≫ a ≫ v ∧
    (((Δ[1] : SSet.{u}) ◁ tip x) ▷ K) ≫ h = snd _ K ≫ a ≫ v ∧
    (sectionSpaceHomEquiv p (target x) K (s ≫ project p x)).val =
      (lastFace x ▷ K) ≫ h := by
  have fixed : ((boundary x).ι ▷ K) ≫ (sectionSpaceHomEquiv p (prism x) K s).val =
      snd _ K ≫ a ≫ pullback.fst p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) := by
    rw [← sectionSpaceHomEquiv_comp_restriction]
    unfold restrict at hs
    rw [hs, sectionSpaceHomEquiv_comp_parameter, input, Equiv.apply_symm_apply,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  refine ⟨?_, ?_, restrictAt_family p (lastFace x) (prism x) _ (prism_target x) s⟩
  · rw [← glue_right, comp_whiskerRight, Category.assoc, fixed,
      CartesianMonoidalCategory.whiskerRight_snd_assoc]
  · rw [← glue_left, comp_whiskerRight, Category.assoc, fixed,
      CartesianMonoidalCategory.whiskerRight_snd_assoc]

private lemma onId :
    tip x ≫ lastFace x = leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) ≫
      (boundary x).inl ≫ (boundary x).ι := by
  rw [glue_left, lastFace, leftCylinderEndpoint, leftCylinderEndpoint,
    CartesianMonoidalCategory.lift_whiskerLeft, CartesianMonoidalCategory.comp_lift,
    SSet.comp_const, Category.id_comp, Category.comp_id]

private lemma eval {K : SSet.{u}} (a : K ⟶ fiber p x)
    (s : K ⟶ sectionSpace p (prism x)) (h : s ≫ restrict p x = a ≫ input p x) :
    (s ≫ project p x) ≫ pointUndercategorySectionEvaluation p x = a := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointUndercategorySectionEvaluation_fst_eq_family]
    change lift _ _ ≫ (tip x ▷ K) ≫
      (sectionSpaceHomEquiv p (target x) K (s ≫ project p x)).val = _
    unfold project
    rw [restrictAt_family, ← Category.assoc (tip x ▷ K), ← comp_whiskerRight, onId,
      comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      ← sectionSpaceHomEquiv_comp_restriction]
    change _ ≫ _ ≫ _ ≫ (sectionSpaceHomEquiv p _ K (s ≫ restrict p x)).val = _
    rw [h, sectionSpaceHomEquiv_comp_parameter, input, Equiv.apply_symm_apply]
    simp only [CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      CartesianMonoidalCategory.whiskerRight_snd_assoc, CartesianMonoidalCategory.lift_snd_assoc,
      Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- On the actual Yoneda map obtained by endpoint transport, evaluation at the identity
recovers the input as a strict map of simplicial sets. -/
theorem project_section (s : fiber p x ⟶ sectionSpace p (prism x))
    (hs : s ≫ restrict p x = input p x) :
    (s ≫ project p x) ≫ pointUndercategorySectionEvaluation p x = 𝟙 _ :=
  eval p x (𝟙 _) s (hs.trans (Category.id_comp _).symm)

variable (f : X ⟶ X') (hf : f ≫ q = p)

private theorem post_restrict {B A : SSet.{u}} (i : A ⟶ B) (g : B ⟶ C) :
    sectionSpacePostcompose p q f hf g ≫ sectionSpaceRestriction i q g =
      sectionSpaceRestriction i p g ≫ sectionSpacePostcompose p q f hf (i ≫ g) := by
  apply (sectionSpaceHomEquiv q _ _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_postcompose]
  have h := sectionSpaceHomEquiv_comp_postcompose p q f hf g (𝟙 (sectionSpace p g))
  rw [Category.id_comp] at h
  have r := sectionSpaceHomEquiv_comp_restriction p g i (𝟙 (sectionSpace p g))
  rw [Category.id_comp] at r
  rw [h, r, Category.assoc]

private theorem project_post :
    sectionSpacePostcompose p q f hf (prism x) ≫ project q x =
      project p x ≫ sectionSpacePostcompose p q f hf (target x) := by
  have h {A B : SSet.{u}} (i : A ⟶ B) (g : B ⟶ C)
      (a : A ⟶ C) (ha : i ≫ g = a) :
      sectionSpacePostcompose p q f hf g ≫ restrictAt q i g a ha =
        restrictAt p i g a ha ≫ sectionSpacePostcompose p q f hf a := by
    subst a
    exact post_restrict p q f hf i g
  exact h (lastFace x) (prism x) (target x) (prism_target x)

private theorem input_post :
    input p x ≫ sectionSpacePostcompose p q f hf ((boundary x).ι ≫ prism x) =
      vertexFiberMap p q f hf (SSet.const x) ≫ input q x := by
  apply (sectionSpaceHomEquiv q _ _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_postcompose, sectionSpaceHomEquiv_comp_parameter,
    input, input, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
    vertexFiberMap, pullback.lift_fst]

/-- All simultaneous dependent arrows with the required source and identity values,
including their input, before applying the transport projection. -/
abbrev lifts := pullback (restrict p x) (input p x)

/-- Path from the given center to the variable dependent lift, over its entire
prescribed boundary. The interval parameter is the last factor. -/
structure Contraction (t : fiber p x ⟶ sectionSpace p (prism x)) where
  hom : lifts p x ⊗ coherentIso.{u} ⟶ sectionSpace p (prism x)
  start : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ hom =
    pullback.snd (restrict p x) (input p x) ≫ t
  finish : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ hom =
    pullback.fst (restrict p x) (input p x)
  over : hom ≫ restrict p x =
    fst (lifts p x) coherentIso ≫ pullback.snd (restrict p x) (input p x) ≫ input p x

/-- Every normalized choice of centers admits a contraction with the required orientation. -/
theorem exists_contraction (hp : leftFibrations p) (t : fiber p x ⟶ sectionSpace p (prism x))
    (ht : t ≫ restrict p x = input p x) : Nonempty (Contraction p x t) := by
  have h : (pullback.snd (restrict p x) (input p x) ≫ t) ≫ restrict p x =
      pullback.snd (restrict p x) (input p x) ≫ input p x := by rw [Category.assoc, ht]
  obtain ⟨H, h₀, h₁, hR⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (source_rlp p x hp) h (pullback.condition (f := restrict p x) (g := input p x))
  exact ⟨⟨H, h₀, h₁, hR⟩⟩

/-- The dependent lift to which the contraction in covariant uniqueness is applied.
Keep the whole postcomposed arrow, including its input in the strict fiber. -/
@[expose] def applied (s : fiber p x ⟶ sectionSpace p (prism x))
    (hs : s ≫ restrict p x = input p x) : fiber p x ⟶ lifts q x :=
  pullback.lift (s ≫ sectionSpacePostcompose p q f hf (prism x))
    (vertexFiberMap p q f hf (SSet.const x)) (by
      unfold restrict at hs ⊢
      rw [Category.assoc, post_restrict, ← Category.assoc, hs, input_post])

private theorem whisker_mark {A B : SSet.{u}} (a : A ⟶ B) (v : coherentIso.{u} _⦋0⦌) :
    lift (𝟙 _) (SSet.const v) ≫ a ▷ coherentIso.{u} =
      a ≫ lift (𝟙 _) (SSet.const v) := by
  simp only [CartesianMonoidalCategory.lift_whiskerRight, CartesianMonoidalCategory.comp_lift,
    Category.id_comp, Category.comp_id, SSet.comp_const]

/-- Naturality of the transport construction on every arrow simultaneously.
The witness is the terminal face of a single comparison of lifts relative to the
source and identity faces. Its evaluation is the specified fiber map throughout. -/
theorem naturality
    (s : fiber p x ⟶ sectionSpace p (prism x)) (hs : s ≫ restrict p x = input p x)
    (t : fiber q x ⟶ sectionSpace q (prism x)) (D : Contraction q x t) :
    let b := vertexFiberMap p q f hf (SSet.const x)
    let A := fiber p x
    let m := sectionSpacePostcompose p q f hf (prism x)
    let n := sectionSpacePostcompose p q f hf (target x)
    let H := (applied p q x f hf s hs ▷ coherentIso.{u}) ≫ D.hom
    lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = b ≫ t ∧
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = s ≫ m ∧
      H ≫ restrict q x = fst A coherentIso ≫ b ≫ input q x ∧
      lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H ≫ project q x = b ≫ t ≫ project q x ∧
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H ≫ project q x =
        (s ≫ project p x) ≫ n ∧
      (H ≫ project q x) ≫ pointUndercategorySectionEvaluation q x = fst A coherentIso ≫ b := by
  let b := vertexFiberMap p q f hf (SSet.const x)
  let m := sectionSpacePostcompose p q f hf (prism x)
  let a := applied p q x f hf s hs
  let H := (a ▷ coherentIso.{u}) ≫ D.hom
  have h₀ : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = b ≫ t := by
    unfold H
    rw [← Category.assoc, whisker_mark, Category.assoc, D.start,
      ← Category.assoc]
    exact congrArg (· ≫ t) (pullback.lift_snd _ _ _)
  have h₁ : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = s ≫ m := by
    unfold H
    rw [← Category.assoc, whisker_mark, Category.assoc, D.finish]
    exact pullback.lift_fst _ _ _
  have h : H ≫ restrict q x = fst _ coherentIso ≫ b ≫ input q x := by
    unfold H
    rw [Category.assoc, D.over, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      ← Category.assoc a]
    exact congrArg (fun r ↦ fst _ coherentIso ≫ r ≫ input q x) (pullback.lift_snd _ _ _)
  refine ⟨h₀, h₁, h, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀, Category.assoc]
  · rw [← Category.assoc, h₁, Category.assoc,
      show m ≫ project q x = _ from project_post p q x f hf, Category.assoc]
  · exact eval q x (fst _ coherentIso ≫ b) H (by rw [Category.assoc]; exact h)

/-- The inverse square includes the specified sections and a comparison relative to
evaluation on the entire strict fiber, as a single map into the actual section space. -/
theorem exists_inverse_square (hp : leftFibrations p) (hq : leftFibrations q) :
    let A := fiber p x
    let b := vertexFiberMap p q f hf (SSet.const x)
    ∃ (u : A ⟶ sectionSpace p (target x))
      (v : fiber q x ⟶ sectionSpace q (target x))
      (K : A ⊗ coherentIso.{u} ⟶ sectionSpace q (target x)),
      u ≫ pointUndercategorySectionEvaluation p x = 𝟙 A ∧
      v ≫ pointUndercategorySectionEvaluation q x = 𝟙 _ ∧
      lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ K = b ≫ v ∧
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ K =
        u ≫ sectionSpacePostcompose p q f hf (target x) ∧
      K ≫ pointUndercategorySectionEvaluation q x = fst A coherentIso ≫ b := by
  obtain ⟨s, hs⟩ := exists_center p x hp
  obtain ⟨t, ht⟩ := exists_center q x hq
  obtain ⟨D⟩ := exists_contraction q x hq t ht
  let H := (applied p q x f hf s hs ▷ coherentIso.{u}) ≫ D.hom
  obtain ⟨_, _, _, h₀, h₁, he⟩ := naturality p q x f hf s hs t D
  exact ⟨s ≫ project p x, t ≫ project q x, H ≫ project q x, project_section p x s hs,
    project_section q x t ht, h₀, h₁, he⟩

end

end LeanFormalizations.Quasicategories.YonedaTransport
