module

public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Right mapping simplicial sets

The right mapping simplicial set from `x` to `y` is the fiber at `x` of
the projection from the slice at `y`. The slice adjunction describes maps
into this fiber by maps from a join that restrict to the two constant
maps. See Lurie, *Higher Topos Theory*, §1.2.2 and Proposition 1.2.9.2.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {X : SSet.{u}}

/-- The fiber of the overcategory projection at the source vertex. -/
noncomputable def rightMappingSpace (x y : X _⦋0⦌) : SSet.{u} :=
  pullback (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

/-- Maps into the fiber over a vertex are maps whose composite is constant there. -/
noncomputable def homFiberAtVertexEquiv {Q T : SSet.{u}} (p : Q ⟶ X)
    (x : X _⦋0⦌) :
    (T ⟶ pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) ≃
      { f : T ⟶ Q // f ≫ p = SSet.const x } where
  toFun f := ⟨f ≫ pullback.fst _ _, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]⟩
  invFun f := pullback.lift f.val (SSet.stdSimplex.isTerminalObj₀.from _) (by
    simpa only [SSet.comp_const] using f.property)
  left_inv f := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := Subtype.ext (pullback.lift_fst _ _ _)

/-- A map to the right mapping simplicial set is a map out of the join with the point,
with constant restrictions at the source and target vertices respectively. -/
noncomputable def rightMappingSpaceHomEquiv (T : SSet.{u}) (x y : X _⦋0⦌) :
    (T ⟶ rightMappingSpace x y) ≃
      { f : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ X //
        simplicialJoinInl T Δ[0] ≫ f = SSet.const x ∧
        simplicialJoinInr T Δ[0] ≫ f = SSet.const y } := by
  let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const y)
  let e := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv T p
  have projection (a : (simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj T ⟶ p) :
      e a ≫ leftJoinExtensionsProjection p.hom = simplicialJoinInl T Δ[0] ≫ a.right :=
    simplicialJoinUnderRight_homEquiv_projection a
  refine (homFiberAtVertexEquiv (leftJoinExtensionsProjection p.hom) x).trans ?_
  refine
    { toFun := ?_
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    let a := e.symm f.val
    have hx : e a ≫ leftJoinExtensionsProjection p.hom = SSet.const x :=
      (congrArg (fun g => g ≫ leftJoinExtensionsProjection p.hom)
        (e.apply_symm_apply f.val)).trans f.property
    exact ⟨a.right, (projection a).symm.trans hx, Under.w a⟩
  · intro f
    let a : (simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj T ⟶ p :=
      Under.homMk f.val f.property.2
    exact ⟨e a, (projection a).trans f.property.1⟩
  · intro f
    apply Subtype.ext
    let a := e.symm f.val
    let b : (simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj T ⟶ p :=
      Under.homMk a.right (Under.w a)
    change e b = f.val
    have hb : b = a := by
      apply Under.UnderMorphism.ext
      rfl
    exact (congrArg e hb).trans (e.apply_symm_apply f.val)
  · intro f
    apply Subtype.ext
    change (e.symm (e (Under.homMk f.val f.property.2))).right = f.val
    rw [e.symm_apply_apply]
    rfl

/-- Restriction in the test simplicial set commutes with the join correspondence. -/
theorem rightMappingSpaceHomEquiv_naturality {T U : SSet.{u}} (x y : X _⦋0⦌)
    (k : U ⟶ T) (f : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv U x y (k ≫ f)).val =
      ((simplicialJoinUnderRight (Δ[0] : SSet.{u})).map k).right ≫
        (rightMappingSpaceHomEquiv T x y f).val := by
  let p : Under (Δ[0] : SSet.{u}) := Under.mk (SSet.const y)
  let adj := simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
  let proj : rightMappingSpace x y ⟶ (leftJoinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj p :=
    pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  change ((adj.homEquiv U p).symm ((k ≫ f) ≫ proj)).right =
    ((simplicialJoinUnderRight (Δ[0] : SSet.{u})).map k).right ≫
      ((adj.homEquiv T p).symm (f ≫ proj)).right
  rw [Category.assoc]
  exact congrArg Under.Hom.right (adj.homEquiv_naturality_left_symm k (f ≫ proj))

/-- The vertices of the right mapping simplicial set are the edges from source to target. -/
noncomputable def rightMappingSpaceVertexEquiv (x y : X _⦋0⦌) :
    (rightMappingSpace x y) _⦋0⦌ ≃ SSet.Edge x y := by
  let s := simplicialJoinStdIso.{u} 0 0
  have hl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ s.hom = SSet.stdSimplex.δ (1 : Fin 2) := by
    dsimp [s]
    rw [simplicialJoinStdIso_inl]
    apply congrArg SSet.stdSimplex.map
    ext j
    fin_cases j
    decide
  have hr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ s.hom = SSet.stdSimplex.δ (0 : Fin 2) := by
    dsimp [s]
    rw [simplicialJoinStdIso_inr]
    apply congrArg SSet.stdSimplex.map
    ext j
    fin_cases j
    decide
  refine (SSet.yonedaEquiv.symm.trans (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y)).trans ?_
  refine
    { toFun := ?_
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    let edgeMap := s.inv ≫ a.val
    have hx : SSet.stdSimplex.δ (1 : Fin 2) ≫ edgeMap = SSet.const x := by
      rw [← hl, Category.assoc]
      simp [edgeMap, a.property.1]
    have hy : SSet.stdSimplex.δ (0 : Fin 2) ≫ edgeMap = SSet.const y := by
      rw [← hr, Category.assoc]
      simp [edgeMap, a.property.2]
    exact SSet.Edge.mk (SSet.yonedaEquiv edgeMap)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hx, SSet.yonedaEquiv_const])
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hy, SSet.yonedaEquiv_const])
  · intro e
    refine ⟨s.hom ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
    · rw [← Category.assoc, hl, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · rw [← Category.assoc, hr, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · intro a
    apply Subtype.ext
    simp
  · intro e
    apply SSet.Edge.ext
    simp

end LeanFormalizations.Quasicategories
