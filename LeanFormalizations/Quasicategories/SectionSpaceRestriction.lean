module

public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Relative simplicial section spaces and restriction

A fixed base diagram determines a point of the simplicial function space.
Its strict fiber parametrizes families of lifts of the diagram. Restricting
the shape gives a pullback of the corresponding function-space comparison.

See the space of sections used in
[HTT Proposition 2.1.3.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L427-L500).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The point of a simplicial function space determined by a diagram. -/
noncomputable abbrev functionSpaceDiagramPoint {B Y : SSet.{u}} (g : B ⟶ Y) :
    (Δ[0] : SSet.{u}) ⟶ (ihom B).obj Y :=
  SSet.yonedaEquiv.symm (functionSpaceVertexEquiv B Y g)

private theorem functionSpaceDiagramPoint_pre {A B Y : SSet.{u}} (i : A ⟶ B) (g : B ⟶ Y) :
    functionSpaceDiagramPoint g ≫ (pre i).app Y = functionSpaceDiagramPoint (i ≫ g) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    (functionSpaceVertexEquiv_pre i g)

/-- The actual pullback fiber over a diagram vertex of the function space. -/
noncomputable abbrev sectionSpace {B X Y : SSet.{u}} (p : X ⟶ Y) (g : B ⟶ Y) : SSet.{u} :=
  pullback ((ihom B).map p) (functionSpaceDiagramPoint g)

/-- Uncurrying the constant family of a diagram gives projection followed by the diagram. -/
theorem uncurry_functionSpaceDiagramPoint {B Y : SSet.{u}} (g : B ⟶ Y) (K : SSet.{u}) :
    uncurry ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[0]) ≫ functionSpaceDiagramPoint g) =
      CartesianMonoidalCategory.fst B K ≫ g := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    stdSimplex.isTerminalObj₀.{u}
  have hp : functionSpaceDiagramPoint g = e.inv ≫ curry' g := by
    unfold functionSpaceDiagramPoint
    rw [Equiv.symm_apply_eq]
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, e]
  rw [hp, ← Category.assoc, uncurry_natural_left, curry', uncurry_curry]
  change B ◁ _ ≫ CartesianMonoidalCategory.fst B (𝟙_ SSet.{u}) ≫ g = _
  rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

/-- Maps into the section space are simplicial families of lifts of the base diagram. -/
@[expose]
noncomputable def sectionSpaceHomEquiv {B X Y : SSet.{u}} (p : X ⟶ Y) (g : B ⟶ Y)
    (K : SSet.{u}) :
    (K ⟶ sectionSpace p g) ≃
      { f : B ⊗ K ⟶ X // f ≫ p = CartesianMonoidalCategory.fst B K ≫ g } where
  toFun h := ⟨uncurry (h ≫ pullback.fst _ _), by
    have hPoint : h ≫ pullback.snd ((ihom B).map p) (functionSpaceDiagramPoint g) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      hPoint, uncurry_functionSpaceDiagramPoint]⟩
  invFun f := pullback.lift (curry f.val) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_functionSpaceDiagramPoint, f.property])
  left_inv h := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Subtype.ext
    change uncurry (pullback.lift _ _ _ ≫ pullback.fst _ _) = f.val
    rw [pullback.lift_fst, uncurry_curry]

/-- The map on section spaces given by precomposing with a map of shapes. -/
@[expose]
noncomputable def sectionSpaceRestriction {A B X Y : SSet.{u}} (i : A ⟶ B)
    (p : X ⟶ Y) (g : B ⟶ Y) : sectionSpace p g ⟶ sectionSpace p (i ≫ g) :=
  pullback.lift (pullback.fst _ _ ≫ (pre i).app X) (pullback.snd _ _) (by
    rw [Category.assoc, ← (pre i).naturality p, ← Category.assoc, pullback.condition,
      Category.assoc, functionSpaceDiagramPoint_pre])

/-- Restriction of the strict fibers is a pullback of the function-space comparison.
The map into the comparison object has the stated composites with both projections. -/
theorem isPullback_sectionSpaceRestriction {A B X Y : SSet.{u}} (i : A ⟶ B)
    (p : X ⟶ Y) (g : B ⟶ Y) (q : MonoidalClosed.internalHom.PullbackObjObj i p) :
    ∃ k : sectionSpace p (i ≫ g) ⟶ q.pt,
      k ≫ q.fst = pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint (i ≫ g)) ∧
      k ≫ q.snd = pullback.snd ((ihom A).map p) (functionSpaceDiagramPoint (i ≫ g)) ≫ functionSpaceDiagramPoint g ∧
      IsPullback (pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g))
        (sectionSpaceRestriction i p g) q.π k := by
  let pA := (ihom A).map p
  let pB := (ihom B).map p
  let gB := functionSpaceDiagramPoint g
  let gA := functionSpaceDiagramPoint (i ≫ g)
  let k := q.isPullback.lift (pullback.fst pA gA)
    (pullback.snd pA gA ≫ gB) (by
      change pullback.fst pA gA ≫ pA = (pullback.snd pA gA ≫ gB) ≫ (pre i).app Y
      rw [pullback.condition, Category.assoc, functionSpaceDiagramPoint_pre])
  have hk₁ : k ≫ q.fst = pullback.fst pA gA := IsPullback.lift_fst _ _ _ _
  have hk₂ : k ≫ q.snd = pullback.snd pA gA ≫ gB := IsPullback.lift_snd _ _ _ _
  have hBottom : IsPullback k (pullback.snd pA gA) q.snd gB := by
    apply IsPullback.of_right _ hk₂ q.isPullback
    rw [hk₁]
    change IsPullback (pullback.fst pA gA) (pullback.snd pA gA) pA (gB ≫ (pre i).app Y)
    rw [functionSpaceDiagramPoint_pre]
    exact IsPullback.of_hasPullback pA gA
  let r := sectionSpaceRestriction i p g
  have hsnd : r ≫ pullback.snd pA gA = pullback.snd pB gB := pullback.lift_snd _ _ _
  have hfst : r ≫ pullback.fst pA gA = pullback.fst pB gB ≫ (pre i).app X :=
    pullback.lift_fst _ _ _
  let π : (ihom B).obj X ⟶ q.pt := q.π
  have hπfst : π ≫ q.fst = (pre i).app X := q.π_fst
  have hπsnd : π ≫ q.snd = pB := q.π_snd
  refine ⟨k, hk₁, hk₂, ?_⟩
  change IsPullback (pullback.fst pB gB) r π k
  refine IsPullback.of_bot ?_ ?_ hBottom
  · rw [hsnd, hπsnd]
    exact IsPullback.of_hasPullback pB gB
  · apply q.hom_ext
    · change (pullback.fst pB gB ≫ π) ≫ q.fst = (r ≫ k) ≫ q.fst
      rw [Category.assoc, hπfst, Category.assoc, hk₁]
      exact hfst.symm
    · change (pullback.fst pB gB ≫ π) ≫ q.snd = (r ≫ k) ≫ q.snd
      rw [Category.assoc, hπsnd, Category.assoc, hk₂]
      exact pullback.condition.trans
        ((congrArg (· ≫ gB) hsnd.symm).trans (Category.assoc r _ _))

end LeanFormalizations.Quasicategories
