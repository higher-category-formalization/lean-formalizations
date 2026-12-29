module

public import RiehlVerity.Quasicategories.PointSliceComma
public import LeanFormalizations.Quasicategories.PointOvercategoryYoneda
public import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
import all RiehlVerity.Quasicategories.PointSliceComma
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import all LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Identity evaluation on the strict target fiber

The point case of [Riehl–Verity, *Elements*, D.6.6, p.530](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=544)
gives the comparison of two models for the slice over a point. We identify its
image of the identity and compare evaluation of actual section families.
The evaluation at the identity is the analytic analogue of the map in
[Rzk sHoTT §9](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/simplicial-hott/09-yoneda.rzk.md#L604-L622).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open MorphismProperty
open CartesianMonoidalCategory (lift snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories.FixedTargetYoneda

noncomputable section

private local instance : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor

variable {X : SSet.{u}} (x : X _⦋0⦌)

local notation "a" => (SSet.const x : Δ[0] ⟶ X)
local notation "V" => pullback (arrowEndpoint X 1) a

/-- The map from the actual join overcategory to the strict fiber of the target
of an arrow. -/
def comparison : leftJoinExtensions a ⟶ V := PointSlice.target x

theorem comparison_source :
    comparison x ≫ pullback.fst (arrowEndpoint X 1) a ≫ arrowEndpoint X 0 =
      leftJoinExtensionsProjection a :=
  PointSlice.target_projection x

theorem comparison_equivalence [X.Quasicategory] : categoricalEquivalences (comparison x) :=
  PointSlice.target_equivalence x

/-- Forgetting the fixed target gives the arrow leg of the point-comma comparison. -/
theorem comparison_arrow :
    comparison x ≫ pullback.fst (arrowEndpoint X 1) a =
      PointSlice.over x ≫ pullback.snd (𝟙 X ⊗ₘ a) (arrowEndpoints X) := by
  change PointSlice.target x ≫ _ =
    (PointSlice.target x ≫ (PointSlice.overSquare x).isoPullback.inv) ≫ _
  rw [Category.assoc]
  congr 1
  let e := (PointSlice.overSquare x).isoPullback
  calc
    _ = e.inv ≫ e.hom ≫ pullback.fst (arrowEndpoint X 1) a := by rw [Iso.inv_hom_id_assoc]
    _ = _ := congrArg (e.inv ≫ ·) (PointSlice.overSquare x).isoPullback_hom_fst

/-- The actual identity arrow in the strict fiber over its target. -/
def identity : (Δ[0] : SSet.{u}) ⟶ V :=
  pullback.lift (a ≫ SimplicialMappingPath.constantPath X) (𝟙 _) (by
    rw [Category.assoc, SimplicialMappingPath.constantPath_endpoint, Category.comp_id, Category.id_comp])

theorem identity_path :
    identity x ≫ pullback.fst (arrowEndpoint X 1) a = a ≫ SimplicialMappingPath.constantPath X :=
  pullback.lift_fst _ _ _

/-- Uncurrying the arrow leg of the identity gives the constant cylinder. -/
theorem identity_cylinder :
    uncurry (identity x ≫ pullback.fst (arrowEndpoint X 1) a) = SSet.const x := by
  rw [identity_path, uncurry_natural_left, SimplicialMappingPath.constantPath,
    uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const]

theorem identity_snd : identity x ≫ pullback.snd (arrowEndpoint X 1) a = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem identity_source :
    identity x ≫ (pullback.fst (arrowEndpoint X 1) a ≫ arrowEndpoint X 0) = a := by
  rw [← Category.assoc, identity_path, Category.assoc, SimplicialMappingPath.constantPath_endpoint,
    Category.comp_id]

private theorem undercategoryIdentity_right (y : X _⦋0⦌) :
    (pointUndercategoryIdentity y).right = SSet.const y := by
  rw [pointUndercategoryIdentity]
  rfl

private theorem underOp_identity :
    opFunctor.map (SSet.const (pointOvercategoryIdentity x) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      (PointSlice.underOp x).hom = SSet.const (pointUndercategoryIdentity (opObjEquiv.symm x)) := by
  rw [op_const, SSet.const_comp]
  congr 1
  apply Under.UnderMorphism.ext
  rw [PointSlice.underOp, Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    joinExtensionsRestrictTo_app_right]
  change _ ≫ ((oppositeJoinSimplexIso (Δ[0] : SSet.{u}) ⦋0⦌).inv ≫
      opFunctor.map (pointOvercategoryIdentity x).right) = _
  rw [pointOvercategoryIdentity_right]
  change _ ≫ ((oppositeJoinSimplexIso (Δ[0] : SSet.{u}) ⦋0⦌).inv ≫
    opFunctor.map (SSet.const x : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X)) = _
  rw [op_const, SSet.comp_const, SSet.comp_const, undercategoryIdentity_right]
  rfl

private theorem undercategory_arrow_identity (y : X _⦋0⦌) :
    ((SSet.const (pointUndercategoryIdentity y) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      pointUndercategoryToFixedSourceArrows y) ≫ fixedSourceArrowsInclusion y =
        SSet.const y ≫ SimplicialMappingPath.constantPath X := by
  let P : SSet.{u} := Δ[0]
  let p : P ⟶ X := SSet.const y
  let e : ((simplicialJoinUnderLeft P).obj P ⟶ Under.mk p) ≃ (P ⟶ joinExtensions p) :=
    (simplicialJoinUnderLeftAdjunction P).homEquiv P (Under.mk p)
  let c : (simplicialJoinUnderLeft P).obj P ⟶ Under.mk p :=
    Under.homMk (SSet.const y) (SSet.comp_const _ _)
  let j : P ⟶ joinExtensions p := SSet.const (pointUndercategoryIdentity y)
  have h : e c = j := by
    apply SSet.yonedaEquiv.injective
    rw [show SSet.yonedaEquiv j = pointUndercategoryIdentity y from SSet.yonedaEquiv_const _,
      ← Category.id_comp (e c), SSet.yonedaEquiv_comp]
    apply Under.UnderMorphism.ext
    change (((simplicialJoinUnderLeftAdjunction P).homEquiv P (Under.mk p) c).app
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))).right = _
    rw [simplicialJoinUnderLeft_homEquiv_app_right, Equiv.symm_apply_apply,
      undercategoryIdentity_right]
    exact SSet.comp_const _ _
  apply uncurry_injective
  rw [← fixedSourceArrowsHomEquiv_uncurry, pointUndercategoryToFixedSourceArrows_computation]
  change cylinderToPrefixPointJoin 0 ≫ (e.symm j).right =
    uncurry (p ≫ SimplicialMappingPath.constantPath X)
  rw [← h, Equiv.symm_apply_apply, uncurry_natural_left, SimplicialMappingPath.constantPath,
    uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]
  change _ ≫ (SSet.const y : simplicialJoin P P ⟶ X) = _ ≫ (SSet.const y : P ⟶ X)
  rw [SSet.comp_const, SSet.comp_const]

private theorem reverse_constant {T : SSet.{u}} :
    opFunctor.map ((SSet.const x : T ⟶ X) ≫ SimplicialMappingPath.constantPath X) ≫
      (PointSlice.reverse X).hom =
    (SSet.const (opObjEquiv.symm x) : T.op ⟶ X.op) ≫ SimplicialMappingPath.constantPath X.op := by
  let I : SSet.{u} := Δ[1]
  have h (Y : SSet.{u}) (y : Y _⦋0⦌) (U : SSet.{u}) :
      (SSet.const y : U ⟶ Y) ≫ SimplicialMappingPath.constantPath Y =
        curry (SSet.const y : I ⊗ U ⟶ Y) := by
    rw [SimplicialMappingPath.constantPath, ← curry_natural_left,
      CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const]
  change opFunctor.map _ ≫ PointSlice.reverseMap X = _
  rw [PointSlice.reverseMap, ← curry_natural_left, ← Category.assoc,
    cylinderReverse_hom_natural, Category.assoc, ← Functor.map_comp, ← uncurry_eq,
    h X x T, uncurry_curry, op_const, SSet.comp_const, h X.op (opObjEquiv.symm x) T.op]

private theorem targetOp_inclusion :
    (PointSlice.targetOp x).hom ≫ fixedSourceArrowsInclusion (opObjEquiv.symm x) =
      opFunctor.map (pullback.fst (arrowEndpoint X 1) a) ≫ (PointSlice.reverse X).hom := by
  exact IsPullback.isoPullback_hom_fst _

/-- The specified comparison sends the identity of the join overcategory to the actual
constant arrow in the strict target fiber. -/
theorem comparison_identity :
    (SSet.const (pointOvercategoryIdentity x) : (Δ[0] : SSet.{u}) ⟶ _) ≫ comparison x =
      identity x := by
  apply pullback.hom_ext
  · rw [identity_path]
    apply opFunctor.map_injective
    apply (cancel_mono (PointSlice.reverse X).hom).1
    rw [Functor.map_comp, Functor.map_comp, comparison, PointSlice.target, Functor.map_preimage,
      Category.assoc, Category.assoc, Category.assoc, ← targetOp_inclusion]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc _ (PointSlice.underOp x).hom, underOp_identity, ← Category.assoc]
    have h := congrArg (stdSimplex.isTerminalObj₀.from ((Δ[0] : SSet.{u}).op) ≫ ·)
      (undercategory_arrow_identity (X := X.op) (opObjEquiv.symm x))
    simp only [← Category.assoc, SSet.comp_const] at h
    exact h.trans (reverse_constant x (T := (Δ[0] : SSet.{u}))).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

local notation "q" => (pullback.fst (arrowEndpoint X 1) a ≫ arrowEndpoint X 0)
local notation "g" => leftJoinExtensionsProjection a

/-- Restrict a section on the strict target fiber along the point-slice comparison. -/
def restriction {E : SSet.{u}} (p : E ⟶ X) : sectionSpace p q ⟶ sectionSpace p g :=
  sectionSpaceRestriction (comparison x) p q ≫
    eqToHom (congrArg (sectionSpace p) (comparison_source x))

/-- Evaluate a section on the strict target fiber at the constant arrow. -/
def evaluation {E : SSet.{u}} (p : E ⟶ X) : sectionSpace p q ⟶ pullback p a :=
  pointSectionEvaluation p q (identity x) ≫
    eqToHom (congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ X ↦ pullback p v) (identity_source x))

/-- The uncurried restriction is precomposition in the slice variable, for
an arbitrary simplicial parameter. -/
theorem restriction_family {E K : SSet.{u}} (p : E ⟶ X) (h : K ⟶ sectionSpace p q) :
    (sectionSpaceHomEquiv p g K (h ≫ restriction x p)).val =
      comparison x ▷ K ≫ (sectionSpaceHomEquiv p q K h).val := by
  have relabel {g₀ g₁ : leftJoinExtensions a ⟶ X} (e : g₀ = g₁)
      (v : K ⟶ sectionSpace p g₀) :
      (sectionSpaceHomEquiv p g₁ K (v ≫ eqToHom (congrArg (sectionSpace p) e))).val =
        (sectionSpaceHomEquiv p g₀ K v).val := by
    subst g₁
    rw [eqToHom_refl, Category.comp_id]
  rw [restriction, ← Category.assoc, relabel (comparison_source x), sectionSpaceHomEquiv_comp_restriction]

theorem evaluation_fst_eq_family {E K : SSet.{u}} (p : E ⟶ X) (h : K ⟶ sectionSpace p q) :
    h ≫ evaluation x p ≫ pullback.fst p a =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        identity x ▷ K ≫ (sectionSpaceHomEquiv p q K h).val := by
  rw [evaluation, Category.assoc, pullback_fst_after_point_cast p (identity_source x),
    pointSectionEvaluation_fst_eq_family]

/-- Restriction followed by evaluation in the join overcategory agrees with
evaluation in the strict target fiber, with values in the very same strict
pullback of the coefficient map. -/
theorem evaluation_square {E : SSet.{u}} (p : E ⟶ X) :
    restriction x p ≫ pointOvercategorySectionEvaluation p x = evaluation x p := by
  let i : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions a := SSet.const (pointOvercategoryIdentity x)
  let K := sectionSpace p q
  apply pullback.hom_ext
  · rw [Category.assoc, pointOvercategorySectionEvaluation_fst_eq_family,
      ← Category.id_comp (restriction x p), restriction_family,
      ← Category.assoc (i ▷ K) (comparison x ▷ K), ← comp_whiskerRight i (comparison x) K]
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
      (i ≫ comparison x) ▷ K ≫ (sectionSpaceHomEquiv p q K (𝟙 K)).val = _
    rw [comparison_identity]
    simpa only [Category.id_comp] using (evaluation_fst_eq_family x p (𝟙 K)).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end

end LeanFormalizations.Quasicategories.FixedTargetYoneda
