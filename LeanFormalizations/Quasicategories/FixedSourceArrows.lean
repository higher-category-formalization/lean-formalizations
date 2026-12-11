module

public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import LeanFormalizations.Quasicategories.LeftRightFibrations

/-!
# The arrow simplicial set with fixed source

The target projection of the strict source fiber is a left fibration
in a quasicategory. Its inner horn fillers come from the simultaneous
endpoint map, and its first outer horn fillers keep the source fixed
and extend the target as prescribed. See HTT Notation 1.2.7.2 and
Definition 2.0.0.3.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open CartesianMonoidalCategory

noncomputable section

/-- The actual strict fiber of the source evaluation over the vertex `x`. -/
@[expose]
def fixedSourceArrows {X : SSet.{u}} (x : X _⦋0⦌) : SSet.{u} :=
  pullback (arrowEndpoint X 0) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

/-- The inclusion of the fixed-source arrows into the arrow simplicial set. -/
@[expose]
def fixedSourceArrowsInclusion {X : SSet.{u}} (x : X _⦋0⦌) :
    fixedSourceArrows x ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  pullback.fst (arrowEndpoint X 0) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

/-- The target evaluation of the actual fixed-source arrows. -/
@[expose]
def fixedSourceArrowsTarget {X : SSet.{u}} (x : X _⦋0⦌) : fixedSourceArrows x ⟶ X :=
  fixedSourceArrowsInclusion x ≫ arrowEndpoint X 1

/-- Fixed-source cylinders represent maps to the strict source fiber. -/
def fixedSourceArrowsHomEquiv {T X : SSet.{u}} (x : X _⦋0⦌) :
    (T ⟶ fixedSourceArrows x) ≃
      {f : (Δ[1] : SSet.{u}) ⊗ T ⟶ X // leftCylinderEndpoint 0 T ≫ f = SSet.const x} := by
  refine (homFiberAtVertexEquiv (arrowEndpoint X 0) x).trans ?_
  refine
    { toFun := fun g ↦ ⟨uncurry g.val, ?_⟩
      invFun := fun f ↦ ⟨curry f.val, (curry_arrowEndpoint 0 f.val).trans f.property⟩
      left_inv := fun g ↦ Subtype.ext (curry_uncurry g.val)
      right_inv := fun f ↦ Subtype.ext (uncurry_curry f.val) }
  rw [← curry_arrowEndpoint, curry_uncurry]
  exact g.property

/-- The actual source-fixed cylinder is the uncurrying of the arrow inclusion. -/
theorem fixedSourceArrowsHomEquiv_uncurry {T X : SSet.{u}} (x : X _⦋0⦌)
    (a : T ⟶ fixedSourceArrows x) :
    (fixedSourceArrowsHomEquiv x a).val = uncurry (a ≫ fixedSourceArrowsInclusion x) := by
  unfold fixedSourceArrowsHomEquiv
  rfl

/-- Changing the test simplicial set precomposes the actual source-fixed cylinder. -/
theorem fixedSourceArrowsHomEquiv_naturality {T U X : SSet.{u}} (x : X _⦋0⦌)
    (i : U ⟶ T) (f : T ⟶ fixedSourceArrows x) :
    (fixedSourceArrowsHomEquiv x (i ≫ f)).val =
      ((Δ[1] : SSet.{u}) ◁ i) ≫ (fixedSourceArrowsHomEquiv x f).val := by
  change uncurry ((i ≫ f) ≫ fixedSourceArrowsInclusion x) =
    ((Δ[1] : SSet.{u}) ◁ i) ≫ uncurry (f ≫ fixedSourceArrowsInclusion x)
  rw [Category.assoc, uncurry_natural_left]

/-- The actual target of a source-fixed cylinder is restriction at vertex 1. -/
theorem fixedSourceArrowsHomEquiv_target {T X : SSet.{u}} (x : X _⦋0⦌)
    (f : T ⟶ fixedSourceArrows x) :
    leftCylinderEndpoint 1 T ≫ (fixedSourceArrowsHomEquiv x f).val = f ≫ fixedSourceArrowsTarget x := by
  change leftCylinderEndpoint 1 T ≫ uncurry (f ≫ fixedSourceArrowsInclusion x) =
    f ≫ fixedSourceArrowsInclusion x ≫ arrowEndpoint X 1
  rw [← curry_arrowEndpoint, curry_uncurry, Category.assoc]

/-- The fixed-source target projection is base change of the ordered endpoint evaluation. -/
theorem isPullback_fixedSourceArrowsTarget {X : SSet.{u}} (x : X _⦋0⦌) :
    IsPullback (fixedSourceArrowsInclusion x) (fixedSourceArrowsTarget x) (arrowEndpoints X)
      (lift (SSet.const x) (𝟙 X)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let π := fixedSourceArrowsInclusion x
  let τ := fixedSourceArrowsTarget x
  let j : X ⟶ X ⊗ X := lift (SSet.const x) (𝟙 X)
  have condition : π ≫ arrowEndpoints X = τ ≫ j := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, arrowEndpoints, lift_fst, Category.assoc, show j ≫ fst X X = SSet.const x from lift_fst _ _,
        SSet.comp_const]
      change pullback.fst (arrowEndpoint X 0) v ≫ arrowEndpoint X 0 = _
      rw [pullback.condition, SSet.comp_const]
      rfl
    · rw [Category.assoc, arrowEndpoints, lift_snd, Category.assoc, show j ≫ snd X X = 𝟙 X from lift_snd _ _,
        Category.comp_id]
      rfl
  let liftCone (s : PullbackCone (arrowEndpoints X) j) : s.pt ⟶ fixedSourceArrows x :=
    pullback.lift s.fst (SSet.stdSimplex.isTerminalObj₀.from _)
      (by
        rw [SSet.comp_const]
        have hs := congrArg (fun m ↦ m ≫ fst X X) s.condition
        simpa only [Category.assoc, arrowEndpoints, lift_fst, j, SSet.comp_const] using hs)
  have hπ (s : PullbackCone (arrowEndpoints X) j) : liftCone s ≫ π = s.fst := pullback.lift_fst _ _ _
  have hτ (s : PullbackCone (arrowEndpoints X) j) : liftCone s ≫ τ = s.snd := by
    change (liftCone s ≫ π) ≫ arrowEndpoint X 1 = s.snd
    rw [hπ]
    have hs := congrArg (fun m ↦ m ≫ snd X X) s.condition
    simpa only [Category.assoc, arrowEndpoints, lift_snd, j, Category.comp_id] using hs
  apply IsPullback.of_isLimit' ⟨condition⟩
  refine PullbackCone.IsLimit.mk condition liftCone hπ hτ (fun s m hm _ ↦ ?_)
  apply pullback.hom_ext
  · exact hm.trans (hπ s).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The actual target projection of the strict source fiber is a left fibration. -/
theorem leftFibrations_fixedSourceArrowsTarget {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    leftFibrations (fixedSourceArrowsTarget x) := by
  have hInner : SSet.innerFibrations (fixedSourceArrowsTarget x) :=
    SSet.innerFibrations.of_isPullback (isPullback_fixedSourceArrowsTarget x)
      ((SSet.innerFibration_iff _).1 (innerFibration_arrowEndpoints X))
  rintro _ _ _ @⟨n, i, hi⟩
  by_cases hZero : i = 0
  · subst i
    refine ⟨fun {a t} sq ↦ ?_⟩
    let e := fixedSourceArrowsHomEquiv x a
    obtain ⟨c, hc, hx, ht⟩ := exists_cylinder_firstHornExtension_fixedSource x n t
      e.val e.property ((fixedSourceArrowsHomEquiv_target x a).trans sq.w)
    let b := (fixedSourceArrowsHomEquiv x).symm ⟨c, hx⟩
    have hb : (fixedSourceArrowsHomEquiv x b).val = c :=
      congrArg Subtype.val (Equiv.apply_symm_apply (fixedSourceArrowsHomEquiv x) _)
    refine ⟨⟨{ l := b, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (fixedSourceArrowsHomEquiv x).injective
      apply Subtype.ext
      rw [fixedSourceArrowsHomEquiv_naturality, hb]
      exact hc
    · rw [← fixedSourceArrowsHomEquiv_target, hb]
      exact ht
  · exact hInner _ (SSet.horn_ι_mem_innerHornInclusions (Fin.pos_iff_ne_zero.2 hZero) hi)

end

end LeanFormalizations.Quasicategories
