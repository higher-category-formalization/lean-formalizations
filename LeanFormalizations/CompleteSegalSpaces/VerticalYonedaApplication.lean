module

public import LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction
import all LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
import all LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction
import LeanFormalizations.Quasicategories.EdgeTransport

/-!
# The two applications in vertical Yoneda evaluation

A vertical family of maps out of a representable restricts over the
selected base vertex. Applying the restricted family to the identity in
that fiber produces the existing evaluation map in the strict coefficient
fiber. The whole vertical parameter is retained. This supplies the
analytic application formula for
[`evid`](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/simplicial-hott/09-yoneda.rzk.md#L75-L84).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces.VerticalYonedaApplication

open ReedySliceRestriction (family family_comp)
open LeanFormalizations.Quasicategories (pullback_fst_after_point_cast)

noncomputable section

/-- A vertical family in a bisimplicial set reads out at horizontal degree zero. -/
theorem parameterHomEquiv_app {K : SSet.{u}} {B : BisimplicialSet.{u}}
    (f : verticalParameter K ⟶ B) :
    verticalParameterHomEquiv K B f = f.app (op ⦋0⦌) := by
  change (verticallyDiscreteAdjRowZero.homEquiv K (transposeSimplicialSpace B))
    (horizontalColumnFunctors.flip.map f) = _
  rw [Adjunction.homEquiv_apply]
  rfl

/-- Insert a marked point while retaining the vertical parameter. -/
def pointWithParameter {A : BisimplicialSet.{u}} (i : vertexObject ⟶ A) (K : SSet.{u}) :
    verticalParameter K ⟶ A ⊗ verticalParameter K :=
  lift (vertexObjectIsTerminal.from _ ≫ i) (𝟙 _)

theorem pointWithParameter_mark {A : BisimplicialSet.{u}} (i : vertexObject ⟶ A)
    (K : SSet.{u}) :
    pointWithParameter i K ≫ fst A (verticalParameter K) = vertexObjectIsTerminal.from _ ≫ i :=
  CartesianMonoidalCategory.lift_fst _ _

theorem pointWithParameter_comp {A B : BisimplicialSet.{u}} (i : vertexObject ⟶ A)
    (j : A ⟶ B) (K : SSet.{u}) :
    pointWithParameter i K ≫ j ▷ verticalParameter K = pointWithParameter (i ≫ j) K := by
  rw [pointWithParameter, CartesianMonoidalCategory.lift_whiskerRight, Category.assoc]
  rfl

theorem pointWithParameter_parameter {A : BisimplicialSet.{u}} (i : vertexObject ⟶ A)
    (K : SSet.{u}) :
    pointWithParameter i K ≫ snd A (verticalParameter K) = 𝟙 _ :=
  CartesianMonoidalCategory.lift_snd _ _

private theorem objectFiberSquare {E X : BisimplicialSet.{u}} (p : E ⟶ X) (b : vertexObject ⟶ X)
    {v : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌)} (h : verticalPoint b = v) :
    IsPullback ((pullback.fst p b).app (op ⦋0⦌))
      ((pullback.snd p b).app (op ⦋0⦌) ≫ verticalPointIso.inv) (p.app (op ⦋0⦌)) v := by
  let F := (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)
  refine ((IsPullback.of_hasPullback p b).map F).of_iso' (Iso.refl _) (Iso.refl _)
    verticalPointIso (Iso.refl _) (by simp; rfl) (by simp; rfl) (by simp; rfl) ?_
  change verticalPoint b = v ≫ 𝟙 _
  rw [Category.comp_id]
  exact h

/-- The object level of the strict bisimplicial fiber is the strict
simplicial fiber of the object map. -/
def objectFiberIso {E X : BisimplicialSet.{u}} (p : E ⟶ X) (b : vertexObject ⟶ X)
    {v : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌)} (h : verticalPoint b = v) :
    (pullback p b).obj (op ⦋0⦌) ≅ pullback (p.app (op ⦋0⦌)) v :=
  (objectFiberSquare p b h).isoPullback

theorem objectFiberIso_fst {E X : BisimplicialSet.{u}} (p : E ⟶ X) (b : vertexObject ⟶ X)
    {v : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌)} (h : verticalPoint b = v) :
    (objectFiberIso p b h).hom ≫ pullback.fst _ _ = (pullback.fst p b).app (op ⦋0⦌) :=
  (objectFiberSquare p b h).isoPullback_hom_fst

theorem objectFiberIso_snd {E X : BisimplicialSet.{u}} (p : E ⟶ X) (b : vertexObject ⟶ X)
    {v : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌)} (h : verticalPoint b = v) :
    (objectFiberIso p b h).hom ≫ pullback.snd _ _ =
      (pullback.snd p b).app (op ⦋0⦌) ≫ verticalPointIso.inv :=
  (objectFiberSquare p b h).isoPullback_hom_snd

/-- The chosen mark lifted to the actual fiber over its base point. -/
def pointInFiber {A X : BisimplicialSet.{u}} (g : A ⟶ X) (b : vertexObject ⟶ X)
    (i : vertexObject ⟶ A) (h : i ≫ g = b) : vertexObject ⟶ pullback g b :=
  pullback.lift i (𝟙 _) (by rw [h, Category.id_comp])

theorem pointInFiber_fst {A X : BisimplicialSet.{u}} (g : A ⟶ X) (b : vertexObject ⟶ X)
    (i : vertexObject ⟶ A) (h : i ≫ g = b) :
    pointInFiber g b i h ≫ pullback.fst g b = i :=
  pullback.lift_fst _ _ _

/-- Restrict the whole family over the selected base point. The value of
the restricted family lies in the actual coefficient pullback. -/
def familyInFiber {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (g : A ⟶ X)
    (b : vertexObject ⟶ X) {K : SSet.{u}} (a : K ⟶ verticalSliceMappingSpace p g) :
    pullback g b ⊗ verticalParameter K ⟶ pullback p b :=
  pullback.lift (pullback.fst g b ▷ verticalParameter K ≫ family p g a)
    (vertexObjectIsTerminal.from _) (by
      rw [Category.assoc, family_comp, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ b) (vertexObjectIsTerminal.hom_ext _ _))

theorem familyInFiber_fst {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (g : A ⟶ X)
    (b : vertexObject ⟶ X) {K : SSet.{u}} (a : K ⟶ verticalSliceMappingSpace p g) :
    familyInFiber p g b a ≫ pullback.fst p b =
      pullback.fst g b ▷ verticalParameter K ≫ family p g a :=
  pullback.lift_fst _ _ _

/-- The first projection of point evaluation is application of the actual
uncurried family at the chosen point with the same vertical parameter. -/
theorem evaluation_fst_eq_family {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (f : A ⟶ X)
    (i : vertexObject ⟶ A) {K : SSet.{u}} (h : K ⟶ verticalSliceMappingSpace p f) :
    h ≫ verticalSlicePointEvaluation p f i ≫ pullback.fst _ _ =
      verticalParameterHomEquiv K E (pointWithParameter i K ≫ family p f h) := by
  rw [verticalSlicePointEvaluation, pullback.lift_fst, ← Category.assoc h]
  let m := h ≫ pullback.fst (((ihom A).map p).app (op ⦋0⦌)) (verticalDiagramPoint f)
  let F := (ihom A).obj E
  let t := (verticalParameterHomEquiv K F).symm m
  have ht : verticalParameterHomEquiv K F t = m := Equiv.apply_symm_apply _ _
  have hg : t ≫ evaluationAtPoint i E = pointWithParameter i K ≫ uncurry t := by
    rw [evaluationAtPoint_comp, uncurry_eq, pointWithParameter, ← Category.assoc,
      CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
  change m ≫ (evaluationAtPoint i E).app (op ⦋0⦌) =
    verticalParameterHomEquiv K E (pointWithParameter i K ≫ uncurry t)
  rw [← hg, verticalParameterHomEquiv_postcompose, ht]

/-- Evaluating directly and applying the restriction of the family inside
the chosen base fiber give the same map into the strict coefficient fiber. -/
theorem evaluation_throughFiber {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (g : A ⟶ X)
    (i : vertexObject ⟶ A) (b : vertexObject ⟶ X) (e : i ≫ g = b)
    {v : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌)} (w : verticalPoint b = v)
    {K : SSet.{u}} (a : K ⟶ verticalSliceMappingSpace p g) :
    a ≫ verticalSlicePointEvaluation p g i ≫ eqToHom
        (congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌) ↦ pullback (p.app (op ⦋0⦌)) u)
          ((congrArg verticalPoint e).trans w)) =
      verticalParameterHomEquiv K (pullback p b)
        (pointWithParameter (pointInFiber g b i e) K ≫ familyInFiber p g b a) ≫
          (objectFiberIso p b w).hom := by
  apply pullback.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [Category.assoc, objectFiberIso_fst]
  rw [pullback_fst_after_point_cast (p.app (op ⦋0⦌)) ((congrArg verticalPoint e).trans w),
    evaluation_fst_eq_family, ← verticalParameterHomEquiv_postcompose, Category.assoc,
    familyInFiber_fst, ← Category.assoc, pointWithParameter_comp, pointInFiber_fst]

private theorem verticalPoint_yoneda {X : BisimplicialSet.{u}} (b : vertexObject ⟶ X) :
    SSet.yonedaEquiv (verticalPoint b) = vertexMapEquiv X b := by
  rw [verticalPoint, SSet.yonedaEquiv_comp]
  let t := SSet.yonedaEquiv (X := vertexObject.obj (op ⦋0⦌)) verticalPointIso.{u}.hom
  exact (vertexMapEquiv_eq_app X b t).symm

theorem verticalPoint_vertex (X : BisimplicialSet.{u}) (a : Vertex X) :
    verticalPoint ((vertexMapEquiv X).symm a) = SSet.const a := by
  apply SSet.yonedaEquiv.injective
  rw [verticalPoint_yoneda, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]

theorem covariantIdentity_over_vertex (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentableIdentityMap X a ≫ covariantRepresentableProjection X a =
      (vertexMapEquiv X).symm a := by
  apply (vertexMapEquiv X).injective
  rw [← verticalPoint_yoneda, covariantRepresentableIdentityMap_projection,
    SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

/-- At every vertical parameter, covariant Yoneda evaluation first
restricts to the base fiber and then applies the family to the marked
identity there. Both descriptions land in the specified strict fiber. -/
theorem covariantYonedaEvaluation_throughFiber {E X : BisimplicialSet.{u}} (p : E ⟶ X)
    (a : Vertex X) {K : SSet.{u}}
    (s : K ⟶ verticalSliceMappingSpace p (covariantRepresentableProjection X a)) :
    s ≫ covariantYonedaEvaluation p a =
      verticalParameterHomEquiv K (pullback p ((vertexMapEquiv X).symm a))
        (pointWithParameter (pointInFiber (covariantRepresentableProjection X a)
          ((vertexMapEquiv X).symm a) (covariantRepresentableIdentityMap X a)
            (covariantIdentity_over_vertex X a)) K ≫
          familyInFiber p (covariantRepresentableProjection X a) ((vertexMapEquiv X).symm a) s) ≫
            (objectFiberIso p ((vertexMapEquiv X).symm a) (verticalPoint_vertex X a)).hom := by
  unfold covariantYonedaEvaluation
  exact evaluation_throughFiber p (covariantRepresentableProjection X a)
    (covariantRepresentableIdentityMap X a) ((vertexMapEquiv X).symm a)
    (covariantIdentity_over_vertex X a) (verticalPoint_vertex X a) s

end

end LeanFormalizations.CompleteSegalSpaces.VerticalYonedaApplication
