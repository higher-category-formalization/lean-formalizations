module

public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.JoinExtensions
public import LeanFormalizations.Quasicategories.OneSidedFactorizations
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import all LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import all LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import all LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Cofinality by restriction against one-sided fibrations

HTT Definition 4.1.1.1 tests the actual restriction on simplicial sets of
sections. In the dual test the fibrations are left fibrations. Neither test
requires a quasicategory hypothesis on the source.
-/

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite
open scoped Simplicial
open MonoidalCategory CartesianMonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories

open SSet

@[expose] public section

variable {C D : SSet.{u}}

/-- HTT Definition 4.1.1.1. The test functor is contravariant. -/
def IsRightCofinal (f : C ⟶ D) : Prop :=
  ∀ ⦃X : SSet.{u}⦄ (p : X ⟶ D), rightFibrations p →
    HasSimplicialHomotopyInverse (sectionSpaceRestriction f p (𝟙 D))

/-- The dual test for restriction of limits. -/
def IsLeftCofinal (f : C ⟶ D) : Prop :=
  ∀ ⦃X : SSet.{u}⦄ (p : X ⟶ D), leftFibrations p →
    HasSimplicialHomotopyInverse (sectionSpaceRestriction f p (𝟙 D))

/-- Right-anodyne maps are cofinal by right-fibration lifting. -/
theorem isRightCofinal_of_rightAnodyne {f : C ⟶ D} (hf : rightAnodyneExtensions f) :
    IsRightCofinal f := by
  intro X p hp
  let q := Functor.PullbackObjObj.ofHasPullback internalHom f p
  obtain ⟨k, _, _, h⟩ := isPullback_sectionSpaceRestriction f p (𝟙 D) q
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((monomorphisms SSet.{u}).rlp.of_isPullback h
      (rlp_monomorphisms_internalHomComparison_of_rightAnodyne hf hp q))

/-- Left-anodyne maps satisfy the dual cofinality criterion. -/
theorem isLeftCofinal_of_leftAnodyne {f : C ⟶ D} (hf : leftAnodyneExtensions f) :
    IsLeftCofinal f := by
  intro X p hp
  let q := Functor.PullbackObjObj.ofHasPullback internalHom f p
  obtain ⟨k, _, _, h⟩ := isPullback_sectionSpaceRestriction f p (𝟙 D) q
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((monomorphisms SSet.{u}).rlp.of_isPullback h
      (rlp_monomorphisms_internalHomComparison_of_leftAnodyne hf hp q))

/-- The terminal vertex is the coface that skips vertex zero. -/
theorem isRightCofinal_terminalEndpoint :
    IsRightCofinal (stdSimplex.{u}.δ (0 : Fin 2)) :=
  isRightCofinal_of_rightAnodyne rightAnodyneExtensions_terminalEndpoint

/-- At the terminal vertex the comma simplicial set for the initial
endpoint has no simplices, including degenerate ones. -/
theorem isEmpty_initialEndpoint_comma (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((pullback (stdSimplex.{u}.δ (1 : Fin 2))
      (joinExtensionsProjection (stdSimplex.δ (0 : Fin 2)))).obj d) := by
  let i := stdSimplex.{u}.δ (1 : Fin 2)
  let p := joinExtensionsProjection (stdSimplex.{u}.δ (0 : Fin 2))
  constructor
  intro a
  let v := (pullback i p).map (SimplexCategory.const ⦋0⦌ d.unop 0).op a
  let z := (pullback.snd i p).app (op ⦋0⦌) v
  let t := (joinExtensionsSimplexEquiv _ ⦋0⦌ z).val
  have ht : simplicialJoinInl Δ[0] Δ[0] ≫ t = stdSimplex.δ (0 : Fin 2) :=
    (joinExtensionsSimplexEquiv _ ⦋0⦌ z).property
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := i) (g := p)) (op ⦋0⦌)) v
  have he : p.app (op ⦋0⦌) z = SSet.yonedaEquiv i := by
    have h (w : (Δ[0] : SSet.{u}) _⦋0⦌) : i.app _ w = SSet.yonedaEquiv i := by
      unfold i
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
      rfl
    exact e.symm.trans (h _)
  have h : simplicialJoinInr Δ[0] Δ[0] ≫ t = i := SSet.yonedaEquiv.injective he
  apply not_reversesWalkingArrow ((simplicialJoinStdIso 0 0).inv ≫ t)
  · rw [← joinPoints_inl, Category.assoc, Iso.hom_inv_id_assoc, ht]
  · rw [← joinPoints_inr, Category.assoc, Iso.hom_inv_id_assoc, h]

/-- The initial vertex is left cofinal. -/
theorem isLeftCofinal_initialEndpoint :
    IsLeftCofinal (stdSimplex.{u}.δ (1 : Fin 2)) :=
  isLeftCofinal_of_leftAnodyne leftAnodyneExtensions_initialEndpoint

/-- A lift over a cofinal diagram gives a section. A strict extension
of the original lift is not asserted. -/
theorem IsRightCofinal.exists_section {f : C ⟶ D} (hf : IsRightCofinal f)
    {E : SSet.{u}} (p : E ⟶ D) (hp : rightFibrations p) (a : C ⟶ E) (ha : a ≫ p = f) :
    ∃ s : D ⟶ E, s ≫ p = 𝟙 D := by
  obtain ⟨t, _⟩ := hf p hp
  let K := (Δ[0] : SSet.{u})
  let u := (sectionSpaceHomEquiv p (f ≫ 𝟙 D) K).symm
    ⟨fst C K ≫ a, by rw [Category.assoc, ha, Category.comp_id]⟩
  let s := sectionSpaceHomEquiv p (𝟙 D) K (u ≫ t)
  let b := lift (𝟙 D) (stdSimplex.isTerminalObj₀.from D)
  refine ⟨b ≫ s.val, ?_⟩
  rw [Category.assoc, s.property, Category.comp_id]
  exact lift_fst _ _

/-- The opposite endpoint fails the section test itself. A section of
the overcategory of zero would supply an edge from one to zero. -/
theorem not_isRightCofinal_initialEndpoint :
    ¬ IsRightCofinal (stdSimplex.{u}.δ (1 : Fin 2)) := by
  intro h
  let : Quasicategory (Δ[1] : SSet.{u}) := stdQuasicategory _
  let i := stdSimplex.{u}.δ (1 : Fin 2)
  let j := stdSimplex.{u}.δ (0 : Fin 2)
  let p := leftJoinExtensionsProjection i
  have hm : ∃ a : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions i, a ≫ p = i := by
    dsimp only [p, i]
    rw [stdSimplex.δ_one_eq_const]
    exact ⟨SSet.const (pointOvercategoryIdentity _), by
      rw [SSet.const_comp, leftJoinExtensionsProjection_app_identity]⟩
  obtain ⟨a, ha⟩ := hm
  obtain ⟨s, hs⟩ := h.exists_section p (rightFibrations_leftJoinExtensionsProjection _) a ha
  let v := SSet.yonedaEquiv (j ≫ s)
  let t := (leftJoinExtensionsSimplexEquiv i ⦋0⦌ v).val
  have ht : simplicialJoinInr Δ[0] Δ[0] ≫ t = i :=
    (leftJoinExtensionsSimplexEquiv i ⦋0⦌ v).property
  have hv : p.app (op ⦋0⦌) v = SSet.yonedaEquiv j := by
    dsimp only [v]
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hs, Category.comp_id]
  have he : simplicialJoinInl Δ[0] Δ[0] ≫ t = j := SSet.yonedaEquiv.injective hv
  apply not_reversesWalkingArrow ((simplicialJoinStdIso 0 0).inv ≫ t)
  · rw [← joinPoints_inl, Category.assoc, Iso.hom_inv_id_assoc, he]
  · rw [← joinPoints_inr, Category.assoc, Iso.hom_inv_id_assoc, ht]

/-- Evaluate the homotopy inverse at the identity lift. This gives a
section and a deformation over the base, with its direction fixed by the
second homotopy of the inverse. -/
private theorem deformation_of_section_test (p : C ⟶ D)
    (h : HasSimplicialHomotopyInverse (sectionSpaceRestriction p p (𝟙 D))) :
    ∃ (s : D ⟶ C) (H : C ⊗ Δ[1] ⟶ C),
      s ≫ p = 𝟙 D ∧ SSet.ι₀ ≫ H = p ≫ s ∧ SSet.ι₁ ≫ H = 𝟙 C ∧
      H ≫ p = fst C Δ[1] ≫ p := by
  obtain ⟨t, _, ⟨H⟩⟩ := h
  let K := (Δ[0] : SSet.{u})
  let E := sectionSpace p (p ≫ 𝟙 D)
  let e := sectionSpaceHomEquiv p (p ≫ 𝟙 D) K
  let a : K ⟶ E := e.symm ⟨fst C K, by rw [Category.comp_id]⟩
  let r := sectionSpaceRestriction p p (𝟙 D)
  let b := sectionSpaceHomEquiv p (𝟙 D) K (a ≫ t)
  let ins (X : SSet.{u}) := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
  let s := ins D ≫ b.val
  have hs : s ≫ p = 𝟙 D := by
    dsimp only [s]
    rw [Category.assoc, b.property, Category.comp_id]
    exact lift_fst _ _
  let k : (Δ[1] : SSet.{u}) ⟶ E :=
    lift (stdSimplex.isTerminalObj₀.from _ ≫ a) (𝟙 _) ≫ H.h
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ k = (a ≫ t) ≫ r := by
    have hh : stdSimplex.δ (1 : Fin 2) ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ a)
        (𝟙 (Δ[1] : SSet.{u})) = a ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, SSet.ι₀_fst, Category.comp_id]
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 K), Category.id_comp]
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    dsimp only [k]
    rw [← Category.assoc, hh, Category.assoc, H.h₀, Category.assoc]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ k = a := by
    have hh : stdSimplex.δ (0 : Fin 2) ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ a)
        (𝟙 (Δ[1] : SSet.{u})) = a ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, SSet.ι₁_fst, Category.comp_id]
        rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 K), Category.id_comp]
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    dsimp only [k]
    rw [← Category.assoc, hh, Category.assoc, H.h₁, Category.comp_id]
  let L := sectionSpaceHomEquiv p (p ≫ 𝟙 D) Δ[1] k
  have hi : ins C ≫ fst C K = 𝟙 C := lift_fst _ _
  refine ⟨s, L.val, hs, ?_, ?_, by simpa only [Category.comp_id] using L.property⟩
  · have he := sectionSpaceHomEquiv_comp_parameter p (p ≫ 𝟙 D) k (stdSimplex.δ (1 : Fin 2))
    rw [h₀, sectionSpaceHomEquiv_comp_restriction, whiskerLeft_δ_source] at he
    have hn : ins C ≫ p ▷ K = p ≫ ins D := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, hi, Category.id_comp,
          Category.assoc, show ins D ≫ fst D K = 𝟙 D from lift_fst _ _, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have h' := congrArg (ins C ≫ ·) he.symm
    rw [← Category.assoc, ← Category.assoc, hi, Category.id_comp,
      ← Category.assoc (ins C), hn, Category.assoc (p : C ⟶ D)] at h'
    exact h'
  · have he := sectionSpaceHomEquiv_comp_parameter p (p ≫ 𝟙 D) k (stdSimplex.δ (0 : Fin 2))
    rw [h₁, whiskerLeft_δ_target] at he
    have ha : (e a).val = fst C K := congrArg Subtype.val (e.apply_symm_apply _)
    have h' := congrArg (ins C ≫ ·) he.symm
    rw [← Category.assoc, ← Category.assoc, hi, Category.id_comp] at h'
    exact h'.trans ((congrArg (ins C ≫ ·) ha).trans hi)

open HomotopicalAlgebra in
open scoped SSet.modelCategoryQuillen in
private theorem trivial_fiber_of_deformation (p : C ⟶ D) (v : (Δ[0] : SSet.{u}) ⟶ D)
    [KanComplex (pullback p v)] (s : D ⟶ C) (hs : s ≫ p = 𝟙 D)
    (H : C ⊗ Δ[1] ⟶ C) (h₀ : SSet.ι₀ ≫ H = p ≫ s) (h₁ : SSet.ι₁ ≫ H = 𝟙 C)
    (h : H ≫ p = fst C Δ[1] ≫ p) :
    (monomorphisms SSet.{u}).rlp (terminal.from (pullback p v)) := by
  let F := pullback p v
  let j := pullback.fst p v
  let q := pullback.snd p v
  let t := pullback.lift (v ≫ s) (𝟙 (Δ[0] : SSet.{u})) (by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have ht : t ≫ j = v ≫ s := pullback.lift_fst _ _ _
  have hw : j ≫ p = q ≫ v := pullback.condition
  let k := pullback.lift (j ▷ (Δ[1] : SSet.{u}) ≫ H) (fst F Δ[1] ≫ q) (by
    rw [Category.assoc, h, ← Category.assoc, whiskerRight_fst, Category.assoc, hw,
      Category.assoc])
  have hk : k ≫ j = j ▷ (Δ[1] : SSet.{u}) ≫ H := pullback.lift_fst _ _ _
  have hka : SSet.ι₀ ≫ k = q ≫ t := by
    apply pullback.hom_ext
    · change _ ≫ j = _ ≫ j
      rw [Category.assoc, hk, SSet.ι₀_comp_assoc, h₀, ← Category.assoc, hw,
        Category.assoc, Category.assoc q, ht]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hkb : SSet.ι₁ ≫ k = 𝟙 F := by
    apply pullback.hom_ext
    · change _ ≫ j = _ ≫ j
      rw [Category.assoc, hk, SSet.ι₁_comp_assoc, h₁, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let r := terminal.from F
  let a := stdSimplex.isTerminalObj₀.from (⊤_ SSet.{u})
  have ha : q = r ≫ a := stdSimplex.isTerminalObj₀.hom_ext _ _
  apply rlp_monomorphisms_of_fibration_of_fiberwiseHomotopy r (a ≫ t)
    (terminal.hom_ext _ _) k _ hkb (terminal.hom_ext _ _)
  rw [hka, ha, Category.assoc]

/-- A right fibration which is right cofinal is a trivial Kan fibration.
Only its own section test is needed, even for a nonfibrant base. -/
theorem IsRightCofinal.rlp_of_rightFibrations {p : C ⟶ D}
    (h : IsRightCofinal p) (hp : rightFibrations p) :
    (monomorphisms SSet.{u}).rlp p := by
  obtain ⟨s, H, hs, h₀, h₁, hw⟩ := deformation_of_section_test p (h p hp)
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers p hp
  intro v
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let : KanComplex (pullback p v) := kanComplex_pullback_of_rightFibrations p hp v
  exact trivial_fiber_of_deformation p v s hs H h₀ h₁ hw

/-- Dual criterion for left fibrations. -/
theorem IsLeftCofinal.rlp_of_leftFibrations {p : C ⟶ D}
    (h : IsLeftCofinal p) (hp : leftFibrations p) :
    (monomorphisms SSet.{u}).rlp p := by
  obtain ⟨s, H, hs, h₀, h₁, hw⟩ := deformation_of_section_test p (h p hp)
  apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers p hp
  intro v
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let : KanComplex (pullback p v) := kanComplex_pullback_of_leftFibrations p hp v
  exact trivial_fiber_of_deformation p v s hs H h₀ h₁ hw

theorem kanComplex_sectionSpace_right {A E : SSet.{u}} {p : E ⟶ D} (hp : rightFibrations p)
    (g : A ⟶ D) : KanComplex (sectionSpace p g) := by
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  refine kanComplex_pullback_of_rightFibrations ((ihom A).map p) ?_ _
  rintro _ _ _ @⟨n, k, hk⟩
  let j := (horn.{u} (n + 1) k).ι
  let i := initial.to A
  let : Mono i := inferInstanceAs (Mono (initial.to A))
  have hj : rightAnodyneExtensions j := fun _ _ q hq ↦
    hq _ (rightHornInclusions.intro k hk)
  apply ((ihom.adjunction A).hasLiftingProperty_iff j p).1
  exact rightAnodyneExtensions_cartesianPushoutProduct hj
    (.ofIsInitialLeft (curriedTensor _) i j initialIsInitial) _ hp

theorem kanComplex_sectionSpace_left {A E : SSet.{u}} {p : E ⟶ D} (hp : leftFibrations p)
    (g : A ⟶ D) : KanComplex (sectionSpace p g) := by
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  refine kanComplex_pullback_of_leftFibrations ((ihom A).map p) ?_ _
  rintro _ _ _ @⟨n, k, hk⟩
  let j := (horn.{u} (n + 1) k).ι
  let i := initial.to A
  let : Mono i := inferInstanceAs (Mono (initial.to A))
  have hj : leftAnodyneExtensions j := fun _ _ q hq ↦
    hq _ (leftHornInclusions.intro k hk)
  apply ((ihom.adjunction A).hasLiftingProperty_iff j p).1
  exact leftAnodyneExtensions_cartesianPushoutProduct hj
    (.ofIsInitialLeft (curriedTensor _) i j initialIsInitial) _ hp

private theorem restriction_comp {A B E : SSet.{u}} (i : A ⟶ B) (j : B ⟶ C)
    (p : E ⟶ D) (g : C ⟶ D) :
    sectionSpaceRestriction j p g ≫ sectionSpaceRestriction i p (j ≫ g) =
      sectionSpaceRestriction (i ≫ j) p g := by
  apply (sectionSpaceHomEquiv p ((i ≫ j) ≫ g) _).injective
  apply Subtype.ext
  have h (a : A ⟶ C) :
      (sectionSpaceHomEquiv p (a ≫ g) _ (sectionSpaceRestriction a p g)).val =
        a ▷ _ ≫ (sectionSpaceHomEquiv p g _ (𝟙 _)).val := by
    simpa only [Category.id_comp] using sectionSpaceHomEquiv_comp_restriction p g a (𝟙 _)
  rw [h]
  change (sectionSpaceHomEquiv p (i ≫ j ≫ g) _
    (sectionSpaceRestriction j p g ≫ sectionSpaceRestriction i p (j ≫ g))).val = _
  rw [sectionSpaceHomEquiv_comp_restriction, ← Category.id_comp (sectionSpaceRestriction j p g),
    sectionSpaceHomEquiv_comp_restriction, comp_whiskerRight, Category.assoc]

open KanHomotopyCategory in
private theorem inverse_comp_iff {A B E : SSet.{u}} [A.KanComplex] [B.KanComplex] [E.KanComplex]
    (f : A ⟶ B) (g : B ⟶ E) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) ↔ HasSimplicialHomotopyInverse f := by
  let U : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let V : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let W : KanHomotopyCategory.{u} := ⟨E, inferInstance⟩
  let a := classOf (X := U) (Y := V) f
  let b := classOf (X := V) (Y := W) g
  let : IsIso b := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hg
  rw [← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := W),
    ← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := V)]
  change IsIso (a ≫ b) ↔ IsIso a
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_right a b, fun _ ↦ inferInstance⟩

/-- Precomposing with a right-anodyne map preserves and reflects right cofinality. -/
theorem isRightCofinal_comp_iff_of_rightAnodyne {A : SSet.{u}} {i : A ⟶ C}
    (hi : rightAnodyneExtensions i) (f : C ⟶ D) :
    IsRightCofinal (i ≫ f) ↔ IsRightCofinal f := by
  have h (E : SSet.{u}) (p : E ⟶ D) (hp : rightFibrations p) :
      HasSimplicialHomotopyInverse (sectionSpaceRestriction (i ≫ f) p (𝟙 D)) ↔
        HasSimplicialHomotopyInverse (sectionSpaceRestriction f p (𝟙 D)) := by
    let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
    obtain ⟨_, _, _, hs⟩ := isPullback_sectionSpaceRestriction i p (f ≫ 𝟙 D) q
    let : KanComplex (sectionSpace p (𝟙 D)) := kanComplex_sectionSpace_right hp _
    let : KanComplex (sectionSpace p (f ≫ 𝟙 D)) := kanComplex_sectionSpace_right hp _
    let : KanComplex (sectionSpace p ((i ≫ f) ≫ 𝟙 D)) := kanComplex_sectionSpace_right hp _
    rw [← restriction_comp]
    apply inverse_comp_iff
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((monomorphisms SSet.{u}).rlp.of_isPullback hs
        (rlp_monomorphisms_internalHomComparison_of_rightAnodyne hi hp q))
  exact ⟨fun hf E p hp ↦ (h E p hp).1 (hf p hp), fun hf E p hp ↦ (h E p hp).2 (hf p hp)⟩

/-- Precomposing with a left-anodyne map preserves and reflects left cofinality. -/
theorem isLeftCofinal_comp_iff_of_leftAnodyne {A : SSet.{u}} {i : A ⟶ C}
    (hi : leftAnodyneExtensions i) (f : C ⟶ D) :
    IsLeftCofinal (i ≫ f) ↔ IsLeftCofinal f := by
  have h (E : SSet.{u}) (p : E ⟶ D) (hp : leftFibrations p) :
      HasSimplicialHomotopyInverse (sectionSpaceRestriction (i ≫ f) p (𝟙 D)) ↔
        HasSimplicialHomotopyInverse (sectionSpaceRestriction f p (𝟙 D)) := by
    let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
    obtain ⟨_, _, _, hs⟩ := isPullback_sectionSpaceRestriction i p (f ≫ 𝟙 D) q
    let : KanComplex (sectionSpace p (𝟙 D)) := kanComplex_sectionSpace_left hp _
    let : KanComplex (sectionSpace p (f ≫ 𝟙 D)) := kanComplex_sectionSpace_left hp _
    let : KanComplex (sectionSpace p ((i ≫ f) ≫ 𝟙 D)) := kanComplex_sectionSpace_left hp _
    rw [← restriction_comp]
    apply inverse_comp_iff
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((monomorphisms SSet.{u}).rlp.of_isPullback hs
        (rlp_monomorphisms_internalHomComparison_of_leftAnodyne hi hp q))
  exact ⟨fun hf E p hp ↦ (h E p hp).1 (hf p hp), fun hf E p hp ↦ (h E p hp).2 (hf p hp)⟩

private theorem restriction_id {E : SSet.{u}} (p : E ⟶ D) (g : C ⟶ D) :
    sectionSpaceRestriction (𝟙 C) p g = 𝟙 (sectionSpace p g) := by
  apply (sectionSpaceHomEquiv p g _).injective
  apply Subtype.ext
  have h := sectionSpaceHomEquiv_comp_restriction p g (𝟙 C) (𝟙 _)
  simp only [Category.id_comp, id_whiskerRight] at h
  exact h

private theorem restriction_homotopy {E : SSet.{u}} (p : E ⟶ D) (g : C ⟶ D)
    (f : C ⟶ C) (hf : f ≫ g = g) (H : C ⊗ Δ[1] ⟶ C)
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = 𝟙 C)
    (h : H ≫ g = fst C Δ[1] ≫ g) :
    Nonempty (SSet.Homotopy
      (sectionSpaceRestriction f p g ≫ eqToHom (congrArg (sectionSpace p) hf))
      (𝟙 (sectionSpace p g))) := by
  let S := sectionSpace p g
  let u := sectionSpaceHomEquiv p g S (𝟙 S)
  let I := (Δ[1] : SSet.{u})
  let r := lift (fst C (S ⊗ I)) (snd C (S ⊗ I) ≫ snd S I)
  let a := lift (r ≫ H) (snd C (S ⊗ I) ≫ fst S I)
  have ha : (a ≫ u.val) ≫ p = fst C (S ⊗ I) ≫ g := by
    rw [Category.assoc, u.property, ← Category.assoc, show a ≫ fst C S = r ≫ H from lift_fst _ _,
      Category.assoc, h, ← Category.assoc, show r ≫ fst C I = fst C _ from lift_fst _ _]
  let v := (sectionSpaceHomEquiv p g (S ⊗ I)).symm ⟨a ≫ u.val, ha⟩
  have hv : (sectionSpaceHomEquiv p g _ v).val = a ≫ u.val :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have he (j : S ⟶ S ⊗ I) (e : C ⟶ C ⊗ I)
      (hj : j ≫ fst S I = 𝟙 S) (hr : C ◁ j ≫ r = fst C S ≫ e) :
      (sectionSpaceHomEquiv p g S (j ≫ v)).val = (e ≫ H) ▷ S ≫ u.val := by
    rw [sectionSpaceHomEquiv_comp_parameter, hv, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [a]
      rw [Category.assoc, lift_fst, ← Category.assoc, hr, whiskerRight_fst]
      rw [Category.assoc]
    · dsimp only [a]
      rw [Category.assoc, lift_snd, ← Category.assoc, whiskerLeft_snd,
        Category.assoc, hj, Category.comp_id, whiskerRight_snd]
  refine ⟨simplicialHomotopyOfCylinder v ?_ ?_⟩
  · apply (sectionSpaceHomEquiv p g S).injective
    apply Subtype.ext
    have hR (k : C ⟶ D) (hk : k = g) (w : S ⟶ sectionSpace p k) :
        (sectionSpaceHomEquiv p g S (w ≫ eqToHom (congrArg (sectionSpace p) hk))).val =
          (sectionSpaceHomEquiv p k S w).val := by
      subst k
      simp
    rw [hR _ hf, he SSet.ι₀ SSet.ι₀ (SSet.ι₀_fst _) (by
      apply CartesianMonoidalCategory.hom_ext <;> simp [r, I, SSet.comp_const]), h₀]
    exact (by simpa only [Category.id_comp] using
      (sectionSpaceHomEquiv_comp_restriction p g f (𝟙 S)).symm)
  · apply (sectionSpaceHomEquiv p g S).injective
    apply Subtype.ext
    rw [he SSet.ι₁ SSet.ι₁ (SSet.ι₁_fst _) (by
      apply CartesianMonoidalCategory.hom_ext <;> simp [r, I, SSet.comp_const]), h₁,
      id_whiskerRight, Category.id_comp]

private theorem restriction_inverse_of_trivial {E : SSet.{u}} (f : C ⟶ D)
    (hf : (monomorphisms SSet.{u}).rlp f) (p : E ⟶ D) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction f p (𝟙 D)) := by
  obtain ⟨s, H, hs, h₀, h₁, hw⟩ := exists_coherentSection_of_rlp_monomorphisms hf
  let F := homotopyOfCoherentCylinder H h₀ h₁
  have hF : F.h ≫ f = fst C Δ[1] ≫ f := by
    change (C ◁ (SSet.yonedaEquiv.symm coherentIso.hom.edge : Δ[1] ⟶ _) ≫ H) ≫ f = _
    rw [Category.assoc, hw, ← Category.assoc, whiskerLeft_fst]
  let g := f ≫ 𝟙 D
  have hsg : s ≫ g = 𝟙 D := by rw [show g = _ from Category.comp_id f, hs]
  let back := sectionSpaceRestriction s p g ≫ eqToHom (congrArg (sectionSpace p) hsg)
  refine ⟨back, ?_, ?_⟩
  · have he : sectionSpaceRestriction f p (𝟙 D) ≫ back = 𝟙 _ := by
      dsimp only [back, g]
      rw [← Category.assoc, restriction_comp]
      have h (a : D ⟶ D) (ha : a = 𝟙 D) :
          sectionSpaceRestriction a p (𝟙 D) ≫
            eqToHom (congrArg (sectionSpace p) (show a ≫ 𝟙 D = 𝟙 D by rw [ha, Category.id_comp])) =
          𝟙 _ := by
        subst a
        simp only [eqToHom_refl, Category.comp_id, restriction_id]
      exact h _ hs
    rw [he]
    exact ⟨simplicialHomotopyOfCylinder (fst _ Δ[1]) (SSet.ι₀_fst _) (SSet.ι₁_fst _)⟩
  · have hfsg : (f ≫ s) ≫ g = g := by rw [Category.assoc, hsg]
    have hpre (k : D ⟶ D) (hk : k = 𝟙 D) :
        eqToHom (congrArg (sectionSpace p) hk) ≫ sectionSpaceRestriction f p (𝟙 D) =
          sectionSpaceRestriction f p k ≫
            eqToHom (congrArg (sectionSpace p) (congrArg (f ≫ ·) hk)) := by
      subst k
      simp
    dsimp only [back]
    rw [Category.assoc, hpre _ hsg, ← Category.assoc, restriction_comp]
    exact restriction_homotopy p g (f ≫ s) hfsg F.h F.h₀ F.h₁ hF

theorem isRightCofinal_of_rlp_monomorphisms {f : C ⟶ D}
    (hf : (monomorphisms SSet.{u}).rlp f) : IsRightCofinal f :=
  fun _ p _ ↦ restriction_inverse_of_trivial f hf p

theorem isLeftCofinal_of_rlp_monomorphisms {f : C ⟶ D}
    (hf : (monomorphisms SSet.{u}).rlp f) : IsLeftCofinal f :=
  fun _ p _ ↦ restriction_inverse_of_trivial f hf p

/-- Cofinality is detected by the right-fibration factor. This uses the
actual section test and does not assume the domain is a quasicategory. -/
theorem isRightCofinal_iff_rlp_rightFactor (f : C ⟶ D)
    (F : MapFactorizationData rightAnodyneExtensions rightFibrations f) :
    IsRightCofinal f ↔ (monomorphisms SSet.{u}).rlp F.p := by
  have he : IsRightCofinal f ↔ IsRightCofinal F.p := by
    have h := isRightCofinal_comp_iff_of_rightAnodyne F.hi F.p
    rw [F.fac] at h
    exact h
  exact he.trans ⟨fun h ↦ h.rlp_of_rightFibrations F.hp, isRightCofinal_of_rlp_monomorphisms⟩

/-- Cofinality is detected by the left-fibration factor. This uses the
actual section test and does not assume the domain is a quasicategory. -/
theorem isLeftCofinal_iff_rlp_leftFactor (f : C ⟶ D)
    (F : MapFactorizationData leftAnodyneExtensions leftFibrations f) :
    IsLeftCofinal f ↔ (monomorphisms SSet.{u}).rlp F.p := by
  have he : IsLeftCofinal f ↔ IsLeftCofinal F.p := by
    have h := isLeftCofinal_comp_iff_of_leftAnodyne F.hi F.p
    rw [F.fac] at h
    exact h
  exact he.trans ⟨fun h ↦ h.rlp_of_leftFibrations F.hp, isLeftCofinal_of_rlp_monomorphisms⟩

end

end LeanFormalizations.Quasicategories
