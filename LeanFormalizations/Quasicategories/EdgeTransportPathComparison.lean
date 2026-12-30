module

public import LeanFormalizations.Quasicategories.EdgeTransportNaturality

import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# The path in covariant transport naturality

In the Rzk sHoTT library, `08-covariant.rzk.md`, Proposition 8.17 projects the contraction
of the entire dependent lift, starting at the chosen center. For left fibrations a center is a section
of source evaluation, a dependent lift is an edge section and the first projection is
target evaluation. We compare paths at the level of lifts before projecting.

For `naturality-covariant-fiberwise-transformation`, the map of total spaces is a strict map
over the base. The comparison is relative to the original source and both entire lifts.
It concerns the analytic interpretation of this proof step. It assumes no Rzk evaluator.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.KanHomotopyCategory

open SSet

noncomputable section

-- Present the two ends of the coherent interval by a discrete simplicial set.
private abbrev ends : SSet.{u} := (Functor.const _).obj (ULift.{u} Bool)

private def mark (b : Bool) : coherentIso.{u} _⦋0⦌ :=
  if b then coherentIso.x₁ else coherentIso.x₀

private def tips : ends.{u} ⟶ coherentIso.{u} where
  app d := ↾fun b ↦ (SSet.const (X := ends) (mark b.down)).app d b
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro b
    exact ConcreteCategory.congr_hom ((SSet.const (X := ends) (mark b.down)).naturality f) b

private instance : Mono tips.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro a b h
  apply ULift.ext
  have e := congrArg (fun z : coherentIso.obj d ↦ WalkingIso.equivBool (z.obj 0)) h
  change WalkingIso.equivBool ((mark a.down).obj 0) =
    WalkingIso.equivBool ((mark b.down).obj 0) at e
  have e' : ∀ c : Bool, WalkingIso.equivBool ((mark.{u} c).obj 0) = c := by
    rintro (_ | _) <;> rfl
  rw [e', e'] at e
  exact e

private def faces {B X : SSet.{u}} (r : Bool → (B ⟶ X)) : B ⊗ ends.{u} ⟶ X where
  app d := ↾fun x ↦ (r x.2.down).app d x.1
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom ((r x.2.down).naturality f) x.1

private theorem faces_ext {B X : SSet.{u}} {f g : B ⊗ ends.{u} ⟶ X}
    (h : ∀ b : Bool, lift (𝟙 B) (SSet.const (ULift.up b : ends.{u} _⦋0⦌)) ≫ f =
      lift (𝟙 B) (SSet.const (ULift.up b : ends.{u} _⦋0⦌)) ≫ g) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, b⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h b.down) d) x

private theorem pair_mono {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i tips.{u}).ι := by
  have : Mono (Arrow.mk i).hom := ‹Mono i›
  have : Mono (Arrow.mk tips.{u}).hom := inferInstanceAs (Mono tips.{u})
  exact inferInstanceAs (Mono (Arrow.mk i □ Arrow.mk tips.{u}).hom)


private abbrev atBit (B : SSet.{u}) (b : Bool) : B ⟶ B ⊗ ends.{u} :=
  lift (𝟙 B) (SSet.const (ULift.up b : ends.{u} _⦋0⦌))

private abbrev atMark (B : SSet.{u}) (b : Bool) : B ⟶ B ⊗ coherentIso.{u} :=
  lift (𝟙 B) (SSet.const (mark b))

private theorem atBit_faces {B X : SSet.{u}} (r : Bool → (B ⟶ X)) (b : Bool) :
    atBit B b ≫ faces r = r b := rfl

private theorem atBit_tips (B : SSet.{u}) (b : Bool) :
    atBit B b ≫ (B ◁ tips.{u}) = atMark B b := by
  rw [atBit, CartesianMonoidalCategory.lift_whiskerLeft]
  rfl

private theorem atBit_map {A B : SSet.{u}} (i : A ⟶ B) (b : Bool) :
    atBit A b ≫ (i ▷ ends.{u}) = i ≫ atBit B b := by
  simp only [atBit, CartesianMonoidalCategory.lift_whiskerRight,
    CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]

-- Glue the prescribed restriction to the two ends and fill over the given base.
private theorem relative_over {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i] {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) {f g : B ⟶ X} {b : B ⟶ Y}
    (hf : f ≫ p = b) (hg : g ≫ p = b) (hi : i ≫ f = i ≫ g) :
    ∃ H : B ⊗ coherentIso.{u} ⟶ X,
      atMark B false ≫ H = f ∧ atMark B true ≫ H = g ∧
      (i ▷ coherentIso.{u}) ≫ H = fst A coherentIso ≫ i ≫ f ∧
      H ≫ p = fst B coherentIso ≫ b := by
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i tips.{u}
  have left : P.inl ≫ P.ι = B ◁ tips.{u} := P.inl_ι
  have right : P.inr ≫ P.ι = i ▷ coherentIso.{u} := P.inr_ι
  let r : Bool → (B ⟶ X) := fun k ↦ if k then g else f
  let side := fst A coherentIso.{u} ≫ i ≫ f
  have compat : (i ▷ ends.{u}) ≫ faces r = (A ◁ tips.{u}) ≫ side := by
    apply faces_ext
    intro k
    change atBit A k ≫ _ = atBit A k ≫ _
    rw [← Category.assoc, atBit_map, Category.assoc, atBit_faces, ← Category.assoc,
      atBit_tips]
    simp only [atMark, side, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    cases k
    · rfl
    · exact hi.symm
  let a := P.isPushout.desc (faces r) side compat
  have sq : CommSq a P.ι p (fst B coherentIso ≫ b) := by
    constructor
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc P.inl, left]
      apply faces_ext
      intro k
      change atBit B k ≫ _ = atBit B k ≫ _
      rw [← Category.assoc, atBit_faces, ← Category.assoc, atBit_tips]
      simp only [atMark, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
      cases k
      · exact hf
      · exact hg
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc P.inr, right]
      simp only [side, Category.assoc, hf, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  obtain ⟨l⟩ := ((hp P.ι (pair_mono i)).sq_hasLift sq).exists_lift
  have front : (B ◁ tips.{u}) ≫ l.l = faces r := by
    rw [← left, Category.assoc, l.fac_left, P.isPushout.inl_desc]
  have eq (k : Bool) : atMark B k ≫ l.l = r k := by
    rw [← atBit_tips, Category.assoc, front, atBit_faces]
  refine ⟨l.l, eq false, eq true, ?_, l.fac_right⟩
  rw [← right, Category.assoc, l.fac_left, P.isPushout.inr_desc]

/-- A path of entire dependent lifts with the specified source throughout. -/
structure LiftPath {A X Y : SSet.{u}} (p : X ⟶ Y) (b : A ⟶ Y) (s t : A ⟶ X) where
  hom : A ⊗ coherentIso.{u} ⟶ X
  start : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ hom = s
  finish : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ hom = t
  over : hom ≫ p = fst A coherentIso ≫ b

/-- Two paths of lifts with identical endpoints agree by a square relative to the ends
and over the same base map. The comparison parameter is the last factor. -/
theorem LiftPath.relative {A X Y : SSet.{u}} {p : X ⟶ Y} {b : A ⟶ Y} {s t : A ⟶ X}
    (H K : LiftPath p b s t) (hp : (monomorphisms SSet.{u}).rlp p) :
    ∃ L : LiftPath p (fst A coherentIso ≫ b) H.hom K.hom,
      (lift (𝟙 A) (SSet.const coherentIso.x₀) ▷ coherentIso.{u}) ≫ L.hom =
        fst A coherentIso ≫ s ∧
      (lift (𝟙 A) (SSet.const coherentIso.x₁) ▷ coherentIso.{u}) ≫ L.hom =
        fst A coherentIso ≫ t := by
  let i := A ◁ tips.{u}
  have : Mono i := (tensorLeft A).map_mono tips
  have h : i ≫ H.hom = i ≫ K.hom := by
    apply faces_ext
    intro k
    change atBit A k ≫ (A ◁ tips) ≫ _ = atBit A k ≫ (A ◁ tips) ≫ _
    rw [← Category.assoc, atBit_tips, ← Category.assoc, atBit_tips]
    cases k
    · exact H.start.trans K.start.symm
    · exact H.finish.trans K.finish.symm
  obtain ⟨L, h₀, h₁, hi, hp'⟩ := relative_over i hp H.over K.over h
  have fixed (k : Bool) : (atMark A k ▷ coherentIso.{u}) ≫ L =
      fst A coherentIso ≫ atMark A k ≫ H.hom := by
    rw [← atBit_tips, comp_whiskerRight, Category.assoc, hi,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc]
  refine ⟨⟨L, h₀, h₁, hp'⟩, ?_, ?_⟩
  · exact (fixed false).trans (congrArg (fst A coherentIso ≫ ·) H.start)
  · exact (fixed true).trans (congrArg (fst A coherentIso ≫ ·) H.finish)

variable {X X' Y : SSet.{u}} {x y : Y _⦋0⦌}

/-- The arrow label includes the equations identifying the two endpoint fibers. -/
theorem edgeSourceEvaluation_lifts_monos (q : X' ⟶ Y) (hq : leftFibrations q) (e : Edge x y) :
    (monomorphisms SSet.{u}).rlp (edgeSourceEvaluation q e) := by
  unfold edgeSourceEvaluation
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _
    (rlp_monomorphisms_edgeSectionEvaluation_source q hq (SSet.yonedaEquiv.symm e.edge))
    (rlp_of_isIso _ _)

/-- Any prescribed transport section can be used as the center of a contraction.
The first endpoint is the center and the second is the supplied lift. -/
theorem exists_edgeLiftContraction (q : X' ⟶ Y) (hq : leftFibrations q) (e : Edge x y)
    (t : pullback q (SSet.yonedaEquiv.symm x) ⟶ sectionSpace q (SSet.yonedaEquiv.symm e.edge))
    (ht : t ≫ edgeSourceEvaluation q e = 𝟙 _) :
    Nonempty (LiftPath (edgeSourceEvaluation q e) (edgeSourceEvaluation q e)
      (edgeSourceEvaluation q e ≫ t) (𝟙 _)) := by
  have h : (edgeSourceEvaluation q e ≫ t) ≫ edgeSourceEvaluation q e =
      edgeSourceEvaluation q e := by rw [Category.assoc, ht, Category.comp_id]
  obtain ⟨H, h₀, h₁, hb⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (edgeSourceEvaluation_lifts_monos q hq e) h (Category.id_comp _)
  exact ⟨⟨H, h₀, h₁, hb⟩⟩

variable (p : X ⟶ Y) (q : X' ⟶ Y) (f : X ⟶ X') (hf : f ≫ q = p) (e : Edge x y)
    (s : pullback p (SSet.yonedaEquiv.symm x) ⟶ sectionSpace p (SSet.yonedaEquiv.symm e.edge))
    (t : pullback q (SSet.yonedaEquiv.symm x) ⟶ sectionSpace q (SSet.yonedaEquiv.symm e.edge))

/-- The lift used by covariant naturality is the postcomposed dependent arrow.
Apply the chosen contraction to that lift, preserving the input in the source fiber. -/
@[expose]
def edgeTransportLiftPath (hs : s ≫ edgeSourceEvaluation p e = 𝟙 _)
    (C : LiftPath (edgeSourceEvaluation q e) (edgeSourceEvaluation q e)
      (edgeSourceEvaluation q e ≫ t) (𝟙 _)) :
    LiftPath (edgeSourceEvaluation q e) (vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x))
      (vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x) ≫ t)
      (s ≫ sectionSpacePostcompose p q f hf (SSet.yonedaEquiv.symm e.edge)) := by
  let m := sectionSpacePostcompose p q f hf (SSet.yonedaEquiv.symm e.edge)
  have h : (s ≫ m) ≫ edgeSourceEvaluation q e =
      vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x) := by
    dsimp only [m]
    rw [Category.assoc, sectionSpacePostcompose_edgeSourceEvaluation,
      ← Category.assoc, hs, Category.id_comp]
  have atVertex (v : coherentIso.{u} _⦋0⦌) :
      lift (𝟙 _) (SSet.const v) ≫ ((s ≫ m) ▷ coherentIso.{u}) =
        (s ≫ m) ≫ lift (𝟙 _) (SSet.const v) := by
    simp only [CartesianMonoidalCategory.lift_whiskerRight, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, Category.id_comp, SSet.comp_const]
  refine ⟨((s ≫ m) ▷ coherentIso.{u}) ≫ C.hom, ?_, ?_, ?_⟩
  · rw [← Category.assoc, atVertex coherentIso.x₀, Category.assoc, C.start, ← Category.assoc, h]
  · rw [← Category.assoc, atVertex coherentIso.x₁, Category.assoc, C.finish, Category.comp_id]
  · rw [Category.assoc, C.over, CartesianMonoidalCategory.whiskerRight_fst_assoc, h]

/-- Projecting the specified lift contraction to the last vertex gives the covariant
naturality path, in the order of the two composites in Proposition 8.17. -/
theorem edgeTransportLiftPath_target (hs : s ≫ edgeSourceEvaluation p e = 𝟙 _)
    (C : LiftPath (edgeSourceEvaluation q e) (edgeSourceEvaluation q e)
      (edgeSourceEvaluation q e ≫ t) (𝟙 _)) :
    let H := (edgeTransportLiftPath p q f hf e s t hs C).hom ≫ edgeTargetEvaluation q e
    lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H =
      vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x) ≫ t ≫ edgeTargetEvaluation q e ∧
    lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H =
      (s ≫ edgeTargetEvaluation p e) ≫ vertexFiberMap p q f hf (SSet.yonedaEquiv.symm y) := by
  let L := edgeTransportLiftPath p q f hf e s t hs C
  constructor
  · rw [← Category.assoc, L.start, Category.assoc]
  · rw [← Category.assoc, L.finish, Category.assoc,
      sectionSpacePostcompose_edgeTargetEvaluation, Category.assoc]

/-- Compare the path obtained by contracting the postcomposed lift with any other
over-source comparison. Both vertical sides of this square are constant, even before
target evaluation. Postcomposing its faces with target evaluation compares the paths
of values relative to the two transport composites. -/
theorem edgeTransportLiftPath_relative (hq : leftFibrations q)
    (hs : s ≫ edgeSourceEvaluation p e = 𝟙 _)
    (C : LiftPath (edgeSourceEvaluation q e) (edgeSourceEvaluation q e)
      (edgeSourceEvaluation q e ≫ t) (𝟙 _))
    (K : LiftPath (edgeSourceEvaluation q e) (vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x))
      (vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x) ≫ t)
      (s ≫ sectionSpacePostcompose p q f hf (SSet.yonedaEquiv.symm e.edge))) :
    let A := pullback p (SSet.yonedaEquiv.symm x)
    let b := vertexFiberMap p q f hf (SSet.yonedaEquiv.symm x)
    let H := edgeTransportLiftPath p q f hf e s t hs C
    ∃ L : LiftPath (edgeSourceEvaluation q e) (fst A coherentIso ≫ b) H.hom K.hom,
      (lift (𝟙 A) (SSet.const coherentIso.x₀) ▷ coherentIso.{u}) ≫ L.hom =
        fst A coherentIso ≫ b ≫ t ∧
      (lift (𝟙 A) (SSet.const coherentIso.x₁) ▷ coherentIso.{u}) ≫ L.hom =
        fst A coherentIso ≫ s ≫ sectionSpacePostcompose p q f hf (SSet.yonedaEquiv.symm e.edge) :=
  (edgeTransportLiftPath p q f hf e s t hs C).relative K
    (edgeSourceEvaluation_lifts_monos q hq e)

end

end LeanFormalizations.Quasicategories.KanHomotopyCategory
